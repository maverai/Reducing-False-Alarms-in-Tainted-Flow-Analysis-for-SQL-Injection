#!/bin/bash
# Download the external test material into datasets/. Run from the repository root.
# These are deliberately vulnerable applications: they are only read as text, never executed.
set -e
mkdir -p datasets/heldout && cd datasets
git clone --depth 1 https://github.com/stivalet/PHP-Vulnerability-test-suite.git stivalet
git clone --depth 1 https://github.com/digininja/DVWA.git dvwa
git clone --depth 1 --filter=blob:none --sparse https://github.com/seed-labs/seed-labs.git seedlabs
(cd seedlabs && git sparse-checkout set category-web/Web_SQL_Injection)
cd heldout
git clone --depth 1 https://github.com/Audi-1/sqli-labs.git
git clone --depth 1 https://github.com/OWASP/Vulnerable-Web-Application.git
git clone --depth 1 https://github.com/s4n7h0/xvwa.git
