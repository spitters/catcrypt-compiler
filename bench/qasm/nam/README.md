# Toffoli-level arithmetic circuits

`tof_3`, `tof_4`, `tof_5`, `barenco_tof_3`, `barenco_tof_4` and `vbe_adder_3` are written by
[`generate.py`](generate.py) from the constructions of Nielsen and Chuang (Figure 4.10), Barenco et al.
(Lemma 7.2) and Vedral, Barenco and Ekert. [`check_nam.py`](check_nam.py) compares each with the circuit of
Nam et al. of the same name as a unitary matrix, up to the layout of the ancillae; the reference circuits
are fetched separately.
