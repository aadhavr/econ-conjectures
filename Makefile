PYTHON ?= .venv/bin/python
ENV := MPLCONFIGDIR=/tmp/mplconfig PYTHONHASHSEED=0 LC_ALL=C
CAMPAIGN := campaigns/econ_004_did_minimax

.PHONY: all venv figure tradeoffs verify check lean

all: figure tradeoffs verify

venv:
	python3 -m venv .venv
	.venv/bin/pip install -r requirements.txt

figure:
	$(ENV) $(PYTHON) $(CAMPAIGN)/make_figure.py

tradeoffs:
	$(ENV) $(PYTHON) -O $(CAMPAIGN)/map_tradeoffs.py

verify:
	$(ENV) $(PYTHON) -O $(CAMPAIGN)/verify.py
	$(ENV) $(PYTHON) scripts/check_readme_verification.py

lean:
	bash scripts/verify_lean.sh

check: verify
