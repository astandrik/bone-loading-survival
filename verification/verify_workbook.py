"""Second extraction by a spreadsheet reader, without the audit XML parser."""
import csv
import sys
import io
from pathlib import Path
from collections import Counter
from zipfile import ZipFile
from hashlib import sha256
import openpyxl

book = Path(sys.argv[1]).read_bytes()
if sha256(book).hexdigest()=='e72dfc1853d9c41d54a62f1cfe6b12e9921aae2e0333c321c2cf3ae74ebf3494':
    book = ZipFile(io.BytesIO(book)).read("Table. Detailed data.xlsx")
assert sha256(book).hexdigest()=='0447389a9a29e09f418a13190730d4715fe2e1ffbc529ddf8937c41651943ec1'
work = openpyxl.load_workbook(io.BytesIO(book),read_only=True,data_only=True)
matrix=list(work['Figure 2'].iter_rows(min_row=82,max_row=92,values_only=True))
assert matrix[0][0]=='Figure 2K' and all(not any(row[241:]) for row in matrix)
assert matrix[1][1:241]==matrix[6][1:241]
assert [row[0]for row in matrix[7:]]==['AM','AMD','AF','AFD']
def ages(header,k):
    return Counter(d for d,e in zip(matrix[header][1:241],matrix[k][1:241])if e==1)
observed=Counter()
for k in range(7,11):
    assert sum(ages(6,k).values())==60
    for age,v in ages(6,k).items():
        observed[matrix[k][0],age]=v
assert ages(1,2)==ages(6,7)+ages(6,9)
assert ages(1,3)==ages(6,8)+ages(6,10)
expected=Counter()
with (Path(__file__).resolve().parents[1]/'inputs/ages.csv').open() as f:
    for row in csv.DictReader(f):
        expected[row['group'],int(row['day'])]+=int(row['frequency'])
assert observed==expected
work.close()
print("PASS openpyxl, pooled counts and all 240 group/day entries")
