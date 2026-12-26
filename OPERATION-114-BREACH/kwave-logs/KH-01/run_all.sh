#!/bin/bash
# KH-01 final verification run: 4 scripts, ~86 checks
/home/z/.venv/bin/python3 kh01_verify.py  > kh01_verify.log 2>&1; echo "part1: $?"
/home/z/.venv/bin/python3 kh01_verify2.py > kh01_verify2.log 2>&1; echo "part2: $?"
/home/z/.venv/bin/python3 kh01_verify3.py > kh01_verify3.log 2>&1; echo "part3: $?"
/home/z/.venv/bin/python3 kh01_verify4.py > kh01_verify4.log 2>&1; echo "part4: $?"
grep -h "SUMMARY" kh01_verify*.log
