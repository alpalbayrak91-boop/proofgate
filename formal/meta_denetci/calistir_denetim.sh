#!/usr/bin/env sh
# SPDX-License-Identifier: MIT
set -eu

if [ -f "formal/meta_denetci/meta_denetci_paketi.py" ]; then
  cd formal/meta_denetci
fi

python3 -B -O -W error meta_denetci_paketi.py --surum-yazdir
python3 -B -O -W error meta_denetci_paketi.py --tam-denetim
python3 -B -O -W error -m unittest test_meta_denetci_paketi.py -v
