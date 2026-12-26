"""Read only the Figure 2K cells of the published archive. Standard library only."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import csv
import json
import re
import sys

HOME = Path(__file__).resolve().parents[1]
ARCHIVE = "e72dfc1853d9c41d54a62f1cfe6b12e9921aae2e0333c321c2cf3ae74ebf3494"
BOOK = "0447389a9a29e09f418a13190730d4715fe2e1ffbc529ddf8937c41651943ec1"
GROUPS = ("AM","AMD","AF","AFD")


def get_table(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() == ARCHIVE:
        with ZipFile(BytesIO(raw)) as package:
            raw = package.read("Table. Detailed data.xlsx")
    if sha256(raw).hexdigest() != BOOK:
        raise ValueError("Source does not match the published snapshot")
    with ZipFile(BytesIO(raw)) as book:
        xml = lambda key: ET.fromstring(book.read("xl/" + key))
        sheets = xml("workbook.xml").findall(".//{*}sheet")
        names = [x.get("name") for x in sheets]
        assert names.count("Figure 2") == 1
        sheet = sheets[names.index("Figure 2")]
        rel, = [v for k,v in sheet.attrib.items() if k.endswith("}id")]
        target, = [r.get("Target") for r in xml("_rels/workbook.xml.rels") if r.get("Id") == rel]
        assert target == 'worksheets/sheet2.xml'
        sst = ["".join(t.text or "" for t in v.iterfind(".//{*}t")) for v in xml("sharedStrings.xml")]
        rows = {}
        for row in xml(target).iterfind(".//{*}sheetData/{*}row"):
            i = int(row.attrib["r"])
            if not 82 <= i <= 92:
                continue
            cols = {}
            for cell in row.iterfind("{*}c"):
                key = re.fullmatch(r'([A-Z]+)([0-9]+)',cell.get("r"))
                assert int(key[2]) == i and cell.find('{*}f') is None
                val = cell.findtext('{*}v')
                if val is None:
                    continue
                col = key[1]
                assert col not in cols
                if cell.get("t") == "s":
                    cols[col] = sst[int(val)]
                else:
                    assert float(val).is_integer()
                    cols[col] = int(float(val))
            rows[i] = cols
    assert rows[82] == {"A":"Figure 2K"}
    assert [rows[i]["A"] for i in range(89,93)] == list(GROUPS)
    assert rows[84]["A"].startswith("NOT-DTAL") and rows[85]["A"].startswith("DTAL")
    assert rows[83] == rows[88] and len(rows[83]) == 240
    assert set(rows[83]) == set().union(*(set(rows[j])-{'A'} for j in range(89,93)))
    assert set(rows[83]) == (set(rows[84])|set(rows[85]))-{'A'}
    counts = Counter()
    pooled = Counter()
    disagree = 0
    for col,day in rows[83].items():
        assert day > 0
        subgroup, = [j for j in range(89,93) if col in rows[j]]
        arm, = [j for j in (84,85) if col in rows[j]]
        assert rows[subgroup][col]==rows[arm][col]==1
        counts[GROUPS[subgroup-89],day] += 1
        pooled[arm==85,day] += 1
        disagree += ((arm==85) != (subgroup in (90,92)))
    # Compare the pooled and the sex-specific encodings as multisets.
    recon = Counter()
    for (label,day),v in counts.items():
        recon[label.endswith("D"),day] += v
    assert pooled == recon
    assert all(sum(v for (g,d),v in counts.items() if g==k)==60 for k in GROUPS)
    assert disagree == 16
    return counts, disagree


def encode(counts):
    return "group,day,frequency\n" + "".join(f"{k},{j},{n}\n" for (k,j),n in sorted(counts.items()))


if __name__=='__main__':
    if not __debug__ or len(sys.argv) not in (2,3):
        raise SystemExit("Usage: python3 -B code/source.py DATA.zip [--build]")
    values, diff = get_table(Path(sys.argv[1]))
    out = HOME/'inputs'/'ages.csv'
    b = encode(values).encode()
    if sys.argv[2:] == ['--build'] and not out.exists():
        with out.open('xb') as f:
            f.write(b)
    if b!=out.read_bytes():
        raise ValueError("Derived counts differ from the supplied frequencies")
    print('PASS Figure 2K, 240 events in 4 groups, 16 column differences resolved within ties')
    print('frequency table SHA-256',sha256(b).hexdigest())
