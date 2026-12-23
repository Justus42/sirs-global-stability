module

public import SIRS.VaccinatedStages.Disc
public import SIRS.VaccinatedStages.QuickSlowSmall

@[expose] public section

/-!
# Two infectious stages with vaccination: the supply `(D - θ) (D + d θ)`, larger `R0`

`gain_tilt`: both inequalities for `storesV_tilt` with `d` between `7 / 18` and `1 / 2` and
`P = R0 - 1 ≥ 3 d - 1 / 6`. The function for the susceptible people is again `cap`. For `s < 1` the
first case of `cap_cases` needs the term with the second stage, too.

After multiplication with the denominators the inequalities are polynomials in `P`, `d` and `g = √s`
or `s`. The proofs expand them in the distances to the ends of the intervals, and then all
coefficients are positive.
-/

namespace SIRS.VaccinatedStages

variable {P d s g : ℝ}

/-- `(1 + P) (P - d)` times `s p - (s - 1)` for `p = Λ ((a + b) (s - 1) - 2)`. -/
def tiltC (P d s : ℝ) : ℝ :=
  (1 - s) * (1 + P) * (P - d) - s * P * (2 * P + (1 - d) * (1 - s))

theorem tiltC_pos (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hs : 0 ≤ s)
    (hs1 : s ≤ 16 / 49) : 0 < tiltC P d s := by
  obtain ⟨i, hi⟩ : ∃ i, i = 9 * d - 7 / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 49 / 16 * s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P - (3 * d - 1 / 6) := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; linarith
  have hj0 : 0 ≤ j := by rw [hj, hi]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hd' : d = 7 / 18 + i / 9 := by rw [hi]; ring
  have hP' : P = 3 * d - 1 / 6 + q := by rw [hq]; ring
  have hx' : s = 16 / 49 * a := by rw [ha]; ring
  have key : tiltC P d s =
        1 / 2000 + (a ^ 2 * i ^ 2 * (q ^ 2 / 49 + 4051 * q / 14406 + 61391 / 43218000) + a ^ 2 * i * j * (2
        * q ^ 2 / 49 + 4316 * q / 7203 + 368297 / 7203000) + a ^ 2 * j ^ 2 * (q ^ 2 / 49 + 1527
        * q / 4802 + 506797 / 14406000) + a * c * i ^ 2 * (50 * q ^ 2 / 49 + 499 * q / 147 +
        826559 / 441000) + a * c * i * j * (100 * q ^ 2 / 49 + 920 * q / 147 + 662059 / 220500)
        + a * c * j ^ 2 * (50 * q ^ 2 / 49 + 421 * q / 147 + 525559 / 441000) + c ^ 2 * i ^ 2 *
        (q ^ 2 + 19 * q / 6 + 34991 / 18000) + c ^ 2 * i * j * (2 * q ^ 2 + 52 * q / 9 + 83473 /
        27000) + c ^ 2 * j ^ 2 * (q ^ 2 + 47 * q / 18 + 21991 / 18000)) := by
    unfold tiltC
    rw [hx', hP', hc, hj, hd']; ring
  rw [key]; positivity

theorem tiltC_neg (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hs : 25 / 64 ≤ s)
    (hs1 : s ≤ 1) : tiltC P d s < 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i = 9 * d - 7 / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 64 / 39 * s - 25 / 39 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P - (3 * d - 1 / 6) := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; linarith
  have hj0 : 0 ≤ j := by rw [hj, hi]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hd' : d = 7 / 18 + i / 9 := by rw [hi]; ring
  have hP' : P = 3 * d - 1 / 6 + q := by rw [hq]; ring
  have hx' : s = 25 / 64 + 39 / 64 * a := by rw [ha]; ring
  have key : -tiltC P d s =
        1 / 2000 + (a ^ 2 * i ^ 2 * (2 * q ^ 2 + 16 * q / 3 + 63991 / 18000) + a ^ 2 * i * j * (4 * q ^ 2 +
        28 * q / 3 + 15997 / 3000) + a ^ 2 * j ^ 2 * (2 * q ^ 2 + 4 * q + 3999 / 2000) + a * c *
        i ^ 2 * (139 * q ^ 2 / 64 + 139 * q / 24 + 599731 / 144000) + a * c * i * j * (139 * q ^
        2 / 32 + 973 * q / 96 + 9497 / 1500) + a * c * j ^ 2 * (139 * q ^ 2 / 64 + 139 * q / 32
        + 115577 / 48000) + c ^ 2 * i ^ 2 * (11 * q ^ 2 / 64 + 6701 * q / 24576 + 834473 /
        2304000) + c ^ 2 * i * j * (11 * q ^ 2 / 32 + 2393 * q / 6144 + 1569053 / 3072000) + c ^
        2 * j ^ 2 * (11 * q ^ 2 / 64 + 957 * q / 8192 + 557339 / 3072000)) := by
    unfold tiltC
    rw [hx', hP', hc, hj, hd']; ring
  refine neg_pos.1 ?_
  rw [key]; positivity

theorem tilt_far (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hg : 0 ≤ g)
    (hg1 : g ≤ 5 / 8) :
    0 < tiltC P d (g ^ 2) * (P + (1 - g ^ 2)) + P * (P + (1 - g ^ 2)) * (P - d * (1 - g ^ 2))
      - (1 - g ^ 2 + (1 - g) ^ 2) * P * (1 + P) * (P - d) := by
  obtain ⟨i, hi⟩ : ∃ i, i = 9 * d - 7 / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 8 / 5 * g := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P - (3 * d - 1 / 6) := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; linarith
  have hj0 : 0 ≤ j := by rw [hj, hi]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hd' : d = 7 / 18 + i / 9 := by rw [hi]; ring
  have hP' : P = 3 * d - 1 / 6 + q := by rw [hq]; ring
  have hx' : g = 5 / 8 * a := by rw [ha]; ring
  have key : tiltC P d (g ^ 2) * (P + (1 - g ^ 2))
      + P * (P + (1 - g ^ 2)) * (P - d * (1 - g ^ 2))
      - (1 - g ^ 2 + (1 - g) ^ 2) * P * (1 + P) * (P - d) =
        1 / 2000 + (a ^ 6 * i ^ 3 * (5 * q ^ 3 / 64 + 2647 * q ^ 2 / 8192 + 696421 * q / 1572864 + 6610691 /
        442368000) + a ^ 6 * i ^ 2 * j * (15 * q ^ 3 / 64 + 7511 * q ^ 2 / 8192 + 1937833 * q /
        1572864 + 10179713 / 196608000) + a ^ 6 * i * j ^ 2 * (15 * q ^ 3 / 64 + 7081 * q ^ 2 /
        8192 + 600161 * q / 524288 + 449837 / 8192000) + a ^ 6 * j ^ 3 * (5 * q ^ 3 / 64 + 2217
        * q ^ 2 / 8192 + 186357 * q / 524288 + 1181857 / 65536000) + a ^ 5 * c * i ^ 3 * (25 * q
        ^ 3 / 16 + 32151 * q ^ 2 / 4096 + 78511 * q / 6144 + 71804153 / 13824000) + a ^ 5 * c *
        i ^ 2 * j * (75 * q ^ 3 / 16 + 90903 * q ^ 2 / 4096 + 104789 * q / 3072 + 19433551 /
        1536000) + a ^ 5 * c * i * j ^ 2 * (75 * q ^ 3 / 16 + 85353 * q ^ 2 / 4096 + 61991 * q /
        2048 + 1312973 / 128000) + a ^ 5 * c * j ^ 3 * (25 * q ^ 3 / 16 + 26601 * q ^ 2 / 4096 +
        9151 * q / 1024 + 1061723 / 384000) + a ^ 4 * c ^ 2 * i ^ 3 * (175 * q ^ 3 / 32 + 252055
        * q ^ 2 / 8192 + 667055 * q / 12288 + 140471653 / 5529600) + a ^ 4 * c ^ 2 * i ^ 2 * j *
        (525 * q ^ 3 / 32 + 2149445 * q ^ 2 / 24576 + 2683135 * q / 18432 + 345434459 / 5529600)
        + a ^ 4 * c ^ 2 * i * j ^ 2 * (525 * q ^ 3 / 32 + 2030395 * q ^ 2 / 24576 + 4780895 * q
        / 36864 + 23534257 / 460800) + a ^ 4 * c ^ 2 * j ^ 3 * (175 * q ^ 3 / 32 + 637115 * q ^
        2 / 24576 + 78655 * q / 2048 + 6392669 / 460800) + a ^ 3 * c ^ 3 * i ^ 3 * (125 * q ^ 3
        / 16 + 1565 * q ^ 2 / 32 + 185 * q / 2 + 501767 / 10800) + a ^ 3 * c ^ 3 * i ^ 2 * j *
        (375 * q ^ 3 / 16 + 40255 * q ^ 2 / 288 + 107905 * q / 432 + 3738653 / 32400) + a ^ 3 *
        c ^ 3 * i * j ^ 2 * (375 * q ^ 3 / 16 + 38255 * q ^ 2 / 288 + 96805 * q / 432 + 2056477
        / 21600) + a ^ 3 * c ^ 3 * j ^ 3 * (125 * q ^ 3 / 16 + 12085 * q ^ 2 / 288 + 2405 * q /
        36 + 20867 / 800) + a ^ 2 * c ^ 4 * i ^ 3 * (325 * q ^ 3 / 64 + 4645 * q ^ 2 / 128 +
        1185 * q / 16 + 1691551 / 43200) + a ^ 2 * c ^ 4 * i ^ 2 * j * (975 * q ^ 3 / 64 +
        120215 * q ^ 2 / 1152 + 348365 * q / 1728 + 12722209 / 129600) + a ^ 2 * c ^ 4 * i * j ^
        2 * (975 * q ^ 3 / 64 + 115015 * q ^ 2 / 1152 + 315065 * q / 1728 + 2352727 / 28800) + a
        ^ 2 * c ^ 4 * j ^ 3 * (325 * q ^ 3 / 64 + 36605 * q ^ 2 / 1152 + 1315 * q / 24 + 216553
        / 9600) + a * c ^ 5 * i ^ 3 * (5 * q ^ 3 / 4 + 93 * q ^ 2 / 8 + 641 * q / 24 + 402419 /
        27000) + a * c ^ 5 * i ^ 2 * j * (15 * q ^ 3 / 4 + 2431 * q ^ 2 / 72 + 15887 * q / 216 +
        1530823 / 40500) + a * c ^ 5 * i * j ^ 2 * (15 * q ^ 3 / 4 + 2351 * q ^ 2 / 72 + 14537 *
        q / 216 + 23837 / 750) + a * c ^ 5 * j ^ 3 * (5 * q ^ 3 / 4 + 757 * q ^ 2 / 72 + 491 * q
        / 24 + 79723 / 9000) + c ^ 6 * i ^ 3 * (q ^ 2 + 19 * q / 6 + 34991 / 18000) + c ^ 6 * i
        ^ 2 * j * (3 * q ^ 2 + 161 * q / 18 + 271919 / 54000) + c ^ 6 * i * j ^ 2 * (3 * q ^ 2 +
        151 * q / 18 + 232919 / 54000) + c ^ 6 * j ^ 3 * (q ^ 2 + 47 * q / 18 + 21991 / 18000)) := by
    unfold tiltC
    rw [hx', hP', hc, hj, hd']; ring
  rw [key]; positivity

/-- The condition in `arc` times its denominators, for `(2 g + 1) / (g + 1) ^ 2 = k / l`. -/
def tiltArc (P d s k l : ℝ) : ℝ :=
  2 * P * s * (1 - d) * (1 + P) * (P - d) * l + 4 * P ^ 2 * s * (1 + P) * (P - d) * k
    - (1 + P) ^ 2 * (P - d) ^ 2 * l - (1 + d) ^ 2 * s ^ 2 * P ^ 2 * l

theorem tilt_arc_small (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hg : 4 / 7 ≤ g)
    (hg1 : g ≤ 1) : 0 < tiltArc P d (g ^ 2) (2 * g + 1) ((g + 1) ^ 2) := by
  obtain ⟨i, hi⟩ : ∃ i, i = 9 * d - 7 / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 7 / 3 * g - 4 / 3 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P - (3 * d - 1 / 6) := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; linarith
  have hj0 : 0 ≤ j := by rw [hj, hi]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hc0 : 0 ≤ c := by rw [hc, ha]; linarith
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hd' : d = 7 / 18 + i / 9 := by rw [hi]; ring
  have hP' : P = 3 * d - 1 / 6 + q := by rw [hq]; ring
  have hx' : g = 4 / 7 + 3 / 7 * a := by rw [ha]; ring
  have key : tiltArc P d (g ^ 2) (2 * g + 1) ((g + 1) ^ 2) =
        1 / 2000 + (a ^ 6 * i ^ 4 * (8 * q ^ 4 + 146 * q ^ 3 / 3 + 298 * q ^ 2 / 3 + 2192 * q / 27 + 3357919
        / 162000) + a ^ 6 * i ^ 3 * j * (32 * q ^ 4 + 556 * q ^ 3 / 3 + 3206 * q ^ 2 / 9 + 2444
        * q / 9 + 855973 / 13500) + a ^ 6 * i ^ 2 * j ^ 2 * (48 * q ^ 4 + 264 * q ^ 3 + 1430 * q
        ^ 2 / 3 + 9146 * q / 27 + 5871757 / 81000) + a ^ 6 * i * j ^ 3 * (32 * q ^ 4 + 500 * q ^
        3 / 3 + 282 * q ^ 2 + 5044 * q / 27 + 1486919 / 40500) + a ^ 6 * j ^ 4 * (8 * q ^ 4 +
        118 * q ^ 3 / 3 + 560 * q ^ 2 / 9 + 346 * q / 9 + 1125919 / 162000) + a ^ 5 * c * i ^ 4
        * (36 * q ^ 4 + 1524 * q ^ 3 / 7 + 3144 * q ^ 2 / 7 + 7972 * q / 21 + 6576811 / 63000) +
        a ^ 5 * c * i ^ 3 * j * (144 * q ^ 4 + 5800 * q ^ 3 / 7 + 33812 * q ^ 2 / 21 + 80128 * q
        / 63 + 5070811 / 15750) + a ^ 5 * c * i ^ 2 * j ^ 2 * (216 * q ^ 4 + 8256 * q ^ 3 / 7 +
        15076 * q ^ 2 / 7 + 300428 * q / 189 + 15042271 / 40500) + a ^ 5 * c * i * j ^ 3 * (144
        * q ^ 4 + 744 * q ^ 3 + 8916 * q ^ 2 / 7 + 166048 * q / 189 + 26928299 / 141750) + a ^ 5
        * c * j ^ 4 * (36 * q ^ 4 + 1228 * q ^ 3 / 7 + 5900 * q ^ 2 / 21 + 34256 * q / 189 +
        6870433 / 189000) + a ^ 4 * c ^ 2 * i ^ 4 * (3183 * q ^ 4 / 49 + 19100 * q ^ 3 / 49 +
        39667 * q ^ 2 / 49 + 310118 * q / 441 + 108063731 / 529200) + a ^ 4 * c ^ 2 * i ^ 3 * j
        * (12732 * q ^ 4 / 49 + 72628 * q ^ 3 / 49 + 142050 * q ^ 2 / 49 + 1039382 * q / 441 +
        83682631 / 132300) + a ^ 4 * c ^ 2 * i ^ 2 * j ^ 2 * (19098 * q ^ 4 / 49 + 103284 * q ^
        3 / 49 + 1708166 * q ^ 2 / 441 + 3898922 * q / 1323 + 194006593 / 264600) + a ^ 4 * c ^
        2 * i * j ^ 3 * (12732 * q ^ 4 / 49 + 65084 * q ^ 3 / 49 + 144142 * q ^ 2 / 63 + 718790
        * q / 441 + 21376099 / 56700) + a ^ 4 * c ^ 2 * j ^ 4 * (3183 * q ^ 4 / 49 + 15328 * q ^
        3 / 49 + 222275 * q ^ 2 / 441 + 445240 * q / 1323 + 783619 / 10800) + a ^ 3 * c ^ 3 * i
        ^ 4 * (20308 * q ^ 4 / 343 + 361414 * q ^ 3 / 1029 + 752576 * q ^ 2 / 1029 + 6032923 * q
        / 9261 + 549772117 / 2778300) + a ^ 3 * c ^ 3 * i ^ 3 * j * (81232 * q ^ 4 / 343 +
        196076 * q ^ 3 / 147 + 8068030 * q ^ 2 / 3087 + 6732644 * q / 3087 + 142151714 / 231525)
        + a ^ 3 * c ^ 3 * i ^ 2 * j ^ 2 * (121848 * q ^ 4 / 343 + 649704 * q ^ 3 / 343 +
        10754894 * q ^ 2 / 3087 + 25229032 * q / 9261 + 330219167 / 463050) + a ^ 3 * c ^ 3 * i
        * j ^ 3 * (81232 * q ^ 4 / 343 + 1226284 * q ^ 3 / 1029 + 905230 * q ^ 2 / 441 +
        13939756 * q / 9261 + 255281542 / 694575) + a ^ 3 * c ^ 3 * j ^ 4 * (20308 * q ^ 4 / 343
        + 288290 * q ^ 3 / 1029 + 464006 * q ^ 2 / 1029 + 410819 * q / 1323 + 197044417 /
        2778300) + a ^ 2 * c ^ 4 * i ^ 4 * (9558 * q ^ 4 / 343 + 389169 * q ^ 3 / 2401 + 807990
        * q ^ 2 / 2401 + 1480769 * q / 4802 + 282440191 / 2881200) + a ^ 2 * c ^ 4 * i ^ 3 * j *
        (38232 * q ^ 4 / 343 + 1474654 * q ^ 3 / 2401 + 8624885 * q ^ 2 / 7203 + 22233070 * q /
        21609 + 31265363 / 102900) + a ^ 2 * c ^ 4 * i ^ 2 * j ^ 2 * (57348 * q ^ 4 / 343 +
        2088948 * q ^ 3 / 2401 + 11442121 * q ^ 2 / 7203 + 83019632 * q / 64827 + 13716204571 /
        38896200) + a ^ 2 * c ^ 4 * i * j ^ 3 * (38232 * q ^ 4 / 343 + 187230 * q ^ 3 / 343 +
        6705467 * q ^ 2 / 7203 + 45706018 * q / 64827 + 3532747607 / 19448100) + a ^ 2 * c ^ 4 *
        j ^ 4 * (9558 * q ^ 4 / 343 + 307147 * q ^ 3 / 2401 + 488087 * q ^ 2 / 2401 + 2684347 *
        q / 18522 + 908762719 / 25930800) + a * c ^ 5 * i ^ 4 * (2040 * q ^ 4 / 343 + 79472 * q
        ^ 3 / 2401 + 1136386 * q ^ 2 / 16807 + 9832400 * q / 151263 + 10021568633 / 453789000) +
        a * c ^ 5 * i ^ 3 * j * (8160 * q ^ 4 / 343 + 299584 * q ^ 3 / 2401 + 3998896 * q ^ 2 /
        16807 + 32495732 * q / 151263 + 7718218633 / 113447250) + a * c ^ 5 * i ^ 2 * j ^ 2 *
        (12240 * q ^ 4 / 343 + 421920 * q ^ 3 / 2401 + 47148092 * q ^ 2 / 151263 + 120117716 * q
        / 453789 + 17811012899 / 226894500) + a * c ^ 5 * i * j ^ 3 * (8160 * q ^ 4 / 343 +
        37568 * q ^ 3 / 343 + 27235888 * q ^ 2 / 151263 + 7270052 * q / 50421 + 13686674899 /
        340341750) + a * c ^ 5 * j ^ 4 * (2040 * q ^ 4 / 343 + 61168 * q ^ 3 / 2401 + 5850386 *
        q ^ 2 / 151263 + 13302748 * q / 453789 + 3502798633 / 453789000) + c ^ 6 * i ^ 4 * (113
        * q ^ 4 / 343 + 10757 * q ^ 3 / 7203 + 3844177 * q ^ 2 / 1411788 + 20656543 * q /
        6353046 + 26213589931 / 19059138000) + c ^ 6 * i ^ 3 * j * (452 * q ^ 4 / 343 + 39442 *
        q ^ 3 / 7203 + 9443489 * q ^ 2 / 1058841 + 2405723 * q / 235298 + 242198601 / 58824500)
        + c ^ 6 * i ^ 2 * j ^ 2 * (678 * q ^ 4 / 343 + 17928 * q ^ 3 / 2401 + 22623235 * q ^ 2 /
        2117682 + 75622783 * q / 6353046 + 43973914043 / 9529569000) + c ^ 6 * i * j ^ 3 * (452
        * q ^ 4 / 343 + 4610 * q ^ 3 / 1029 + 5825299 * q ^ 2 / 1058841 + 1430837 * q / 235298 +
        3646532977 / 1588261500) + c ^ 6 * j ^ 4 * (113 * q ^ 4 / 343 + 7171 * q ^ 3 / 7203 +
        4296151 * q ^ 2 / 4235364 + 3653897 * q / 3176523 + 8158916431 / 19059138000)) := by
    unfold tiltArc
    rw [hx', hP', hc, hj, hd']; ring
  rw [key]; positivity

theorem tilt_arc_large (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hs : 1 ≤ s)
    (hs1 : s ≤ 1 + P) :
    0 < tiltArc P d s (140 * (25 * s + 119) - 4900) ((25 * s + 119) ^ 2) := by
  have hP0 : 0 < P := by linarith
  obtain ⟨i, hi⟩ : ∃ i, i = 9 * d - 7 / 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (s - 1) / P := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = P - 1 := ⟨_, rfl⟩
  have hi0 : 0 ≤ i := by rw [hi]; linarith
  have hj0 : 0 ≤ j := by rw [hj, hi]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (sub_nonneg.2 hs) hP0.le
  have hc0 : 0 ≤ c := by rw [hc, ha]; exact sub_nonneg.2 ((div_le_one hP0).2 (by linarith))
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hd' : d = 7 / 18 + i / 9 := by rw [hi]; ring
  have hP' : P = 1 + q := by rw [hq]; ring
  have hx' : s = 1 + P * a := by rw [ha]; field_simp; ring
  have hM := sub_nonneg.2 hP
  have key : tiltArc P d s (140 * (25 * s + 119) - 4900) ((25 * s + 119) ^ 2) =
        (a ^ 4 * (240000 + 650000 * q + 310000 * q ^ 2) + (365000 * a ^ 3 * c + 45000 * a ^ 2 * c ^ 2))
          * (P + 1 / 6 - 3 * d) + (1 + (a ^ 4 * i ^ 2 * (50375 * q ^ 6 / 4 + 277805 * q ^ 5 / 2 + 2083091 * q ^ 4 / 4 + 535197 *
        q ^ 3 + 7879 * q ^ 2 / 3 + 6008 * q / 3 + 1591) + a ^ 4 * i * j * (459625 * q ^ 6 / 18 +
        2573995 * q ^ 5 / 9 + 19894709 * q ^ 4 / 18 + 11568694 * q ^ 3 / 9 + 2275810 * q ^ 2 / 9
        + 548656 * q / 9 + 65774 / 9) + a ^ 4 * j ^ 2 * (4190375 * q ^ 6 / 324 + 7935935 * q ^ 5
        / 54 + 189114947 * q ^ 4 / 324 + 20206415 * q ^ 3 / 27 + 20155313 * q ^ 2 / 81 + 530632
        * q / 9 + 51455 / 9) + a ^ 3 * c * i ^ 2 * (27375 * q ^ 6 + 377470 * q ^ 5 + 3292469 * q
        ^ 4 / 2 + 3089626 * q ^ 3 + 5038211 * q ^ 2 / 2 + 260771 * q + 3236 / 3) + a ^ 3 * c * i
        * j * (494000 * q ^ 6 / 9 + 765040 * q ^ 5 + 30687623 * q ^ 4 / 9 + 59961020 * q ^ 3 / 9
        + 53356291 * q ^ 2 / 9 + 11471614 * q / 9 + 1154704 / 9) + a ^ 3 * c * j ^ 2 * (247625 *
        q ^ 6 / 9 + 3487330 * q ^ 5 / 9 + 285534781 * q ^ 4 / 162 + 289185386 * q ^ 3 / 81 +
        552110615 * q ^ 2 / 162 + 82236319 * q / 81 + 1144996 / 9) + a ^ 2 * c ^ 2 * i ^ 2 *
        (13375 * q ^ 6 + 297970 * q ^ 5 + 1622736 * q ^ 4 + 3575272 * q ^ 3 + 13718715 * q ^ 2 /
        4 + 2328971 * q / 2 + 3311 / 4) + a ^ 2 * c ^ 2 * i * j * (26750 * q ^ 6 + 5391860 * q ^
        5 / 9 + 29835842 * q ^ 4 / 9 + 22569832 * q ^ 3 / 3 + 15319589 * q ^ 2 / 2 + 27690781 *
        q / 9 + 4573661 / 18) + a ^ 2 * c ^ 2 * j ^ 2 * (13375 * q ^ 6 + 2710130 * q ^ 5 / 9 +
        15228914 * q ^ 4 / 9 + 35524432 * q ^ 3 / 9 + 1370727803 * q ^ 2 / 324 + 310159883 * q /
        162 + 81943463 / 324) + a * c ^ 3 * i ^ 2 * (67840 * q ^ 5 + 558672 * q ^ 4 + 1550704 *
        q ^ 3 + 1763088 * q ^ 2 + 767752 * q + 43796) + a * c ^ 3 * i * j * (135680 * q ^ 5 +
        10172608 * q ^ 4 / 9 + 28878208 * q ^ 3 / 9 + 34343168 * q ^ 2 / 9 + 16611344 * q / 9 +
        634840 / 3) + a * c ^ 3 * j ^ 2 * (67840 * q ^ 5 + 5144560 * q ^ 4 / 9 + 14921872 * q ^
        3 / 9 + 18479984 * q ^ 2 / 9 + 1078888 * q + 1504948 / 9) + c ^ 4 * i ^ 2 * (40304 * q ^
        4 + 191736 * q ^ 3 + 282128 * q ^ 2 + 150264 * q + 14383) + c ^ 4 * i * j * (80608 * q ^
        4 + 3512288 * q ^ 3 / 9 + 5363936 * q ^ 2 / 9 + 3092896 * q / 9 + 443182 / 9) + c ^ 4 *
        j ^ 2 * (40304 * q ^ 4 + 1786664 * q ^ 3 / 9 + 2824784 * q ^ 2 / 9 + 1740520 * q / 9 +
        311431 / 9))) := by
    unfold tiltArc
    rw [hx', hP', hc, hj, hd']; ring
  rw [key]; positivity

/-- The condition in `arc`. -/
theorem tilt_arc (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6) (hg : 4 / 7 ≤ g)
    (hgP : g ^ 2 ≤ 1 + P) :
    1 / (4 * (P ^ 2 / ((1 + P) * (P - d))) * g ^ 2)
        + P ^ 2 / ((1 + P) * (P - d)) * (1 / P - -d / P) ^ 2 * g ^ 2 / 4
      < (1 / P + -d / P) / 2 + (2 * g + 1) / (g + 1) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hPd : 0 < P - d := by linarith
  have hg0 : 0 < g := by linarith
  have h1 : ∀ k l : ℝ, 0 < l → 0 < tiltArc P d (g ^ 2) k l →
      1 / (4 * (P ^ 2 / ((1 + P) * (P - d))) * g ^ 2)
        + P ^ 2 / ((1 + P) * (P - d)) * (1 / P - -d / P) ^ 2 * g ^ 2 / 4
      < (1 / P + -d / P) / 2 + k / l := fun k l hl h => by
    have h2 : (1 / P + -d / P) / 2 + k / l - (1 / (4 * (P ^ 2 / ((1 + P) * (P - d))) * g ^ 2)
        + P ^ 2 / ((1 + P) * (P - d)) * (1 / P - -d / P) ^ 2 * g ^ 2 / 4)
        = tiltArc P d (g ^ 2) k l / (4 * P ^ 2 * g ^ 2 * (1 + P) * (P - d) * l) := by
      unfold tiltArc; field_simp; ring
    have h3 : 0 < tiltArc P d (g ^ 2) k l / (4 * P ^ 2 * g ^ 2 * (1 + P) * (P - d) * l) := by
      positivity
    linarith
  rcases le_total g 1 with h | h
  · exact h1 _ _ (by positivity) (tilt_arc_small hd hd1 hP hg h)
  · refine (h1 _ _ (by positivity) (tilt_arc_large hd hd1 hP (one_le_pow₀ h) hgP)).trans_le ?_
    have h2 : 70 / (25 * g ^ 2 + 119) ≤ 1 / (g + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := sq_nonneg (5 * g - 7)
      linarith
    have h3 : 1 / (g + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 : (140 * (25 * g ^ 2 + 119) - 4900) / (25 * g ^ 2 + 119) ^ 2
        = 2 * (70 / (25 * g ^ 2 + 119)) - (70 / (25 * g ^ 2 + 119)) ^ 2 := by field_simp; ring
    have h5 : (2 * g + 1) / (g + 1) ^ 2 = 2 * (1 / (g + 1)) - (1 / (g + 1)) ^ 2 := by
      field_simp; ring
    rw [h4, h5]
    have h6 := mul_nonneg (sub_nonneg.2 h2)
      (by linarith : 0 ≤ 2 - 1 / (g + 1) - 70 / (25 * g ^ 2 + 119))
    linarith

/-- `v c + s v / e + e / v` is at least `c M + 2 g` or at least `2`. -/
theorem tilt_second {c M e v : ℝ} (hc : 0 ≤ c) (he : 0 < e) (hv : 0 < v) (hM : M ≤ max e v) :
    -(v * c) + (2 - g ^ 2 * v / e - e / v) ≤ 2 - 2 * g - c * M ∨
      -(v * c) + (2 - g ^ 2 * v / e - e / v) ≤ 0 := by
  rcases le_total e v with h | h
  · left
    rw [max_eq_right h] at hM
    have h1 := second_le (g := g) he hv
    have h2 := mul_le_mul_of_nonneg_left hM hc
    linarith
  · rw [max_eq_left h] at hM
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = v / e := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hρ1 : ρ ≤ 1 := by rw [hρ]; exact (div_le_one he).2 h
    have h1 : v = ρ * e := by rw [hρ]; field_simp
    have h2 : g ^ 2 * v / e = g ^ 2 * ρ := by rw [h1]; field_simp
    have h3 : e / v = 1 / ρ := by rw [h1]; field_simp
    have h4 : ρ * (c * M) ≤ v * c := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hc) hρ0.le
      rw [h1]; linarith
    rw [h2, h3]
    rcases le_total 1 (c * M + g ^ 2) with h5 | h5
    · right
      have h6 := mul_le_mul_of_nonneg_left h5 hρ0.le
      have h7 : 2 ≤ ρ + 1 / ρ := by
        have h8 : ρ + 1 / ρ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
        have : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
        linarith
      linarith
    · left
      have h6 : 1 ≤ 1 / ρ := (one_le_div hρ0).2 hρ1
      have h7 := mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 (h5.trans h6))
      have h8 : (1 - ρ) * (1 / ρ - (c * M + g ^ 2))
          = 1 / ρ - 1 - (c * M + g ^ 2) + ρ * (c * M + g ^ 2) := by field_simp; ring
      have := sq_nonneg (g - 1)
      linarith

/-- **Both inequalities**, for `d` between `7 / 18` and `1 / 2`. -/
theorem gain_tilt {e v M D : ℝ} (hd : 7 / 18 ≤ d) (hd1 : d ≤ 1 / 2) (hP : 3 * d ≤ P + 1 / 6)
    (hg : 0 ≤ g) (hg1 : g ≠ 1) (hgP : g ^ 2 ≤ 1 + P) (he : 0 < e) (hv : 0 < v) (hM0 : 0 ≤ M)
    (hM : M ≤ max e v) (hDM : 1 / P * (g ^ 2 - 1) < D → 1 - 1 / P * (g ^ 2 - 1) ≤ M) :
    gain₀ (g ^ 2) e (cap (P ^ 2 / ((1 + P) * (P - d))) (1 / P + -d / P) (g ^ 2)) D
        - P ^ 2 / ((1 + P) * (P - d)) * ((D - 1 / P * (g ^ 2 - 1)) * (D - -d / P * (g ^ 2 - 1))) < 0 ∧
      gain₁ (g ^ 2) e v (cap (P ^ 2 / ((1 + P) * (P - d))) (1 / P + -d / P) (g ^ 2)) D
        - P ^ 2 / ((1 + P) * (P - d)) * ((D - 1 / P * (g ^ 2 - 1)) * (D - -d / P * (g ^ 2 - 1)))
          < 0 := by
  have hP0 : 0 < P := by linarith
  have hPd : 0 < P - d := by linarith
  obtain ⟨Λ, hΛe⟩ : ∃ Λ, Λ = P ^ 2 / ((1 + P) * (P - d)) := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛe]; positivity
  have hC : (g ^ 2 * (Λ * ((1 / P + -d / P) * (g ^ 2 - 1) - 2)) - (g ^ 2 - 1)) * ((1 + P) * (P - d))
      = tiltC P d (g ^ 2) := by
    rw [hΛe]; unfold tiltC; field_simp; ring
  rw [← hΛe]
  rcases cap_cases hΛ (1 / P + -d / P) (sq_nonneg g) with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · obtain ⟨p, hp⟩ : ∃ p, p = cap Λ (1 / P + -d / P) (g ^ 2) := ⟨_, rfl⟩
    rw [← hp] at h2 h3 ⊢
    rw [← h3] at hC
    obtain ⟨c, hc⟩ : ∃ c, c = g ^ 2 * p - (g ^ 2 - 1) := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; exact sub_pos.2 h2
    rw [← hc] at hC
    have hC0 : 0 < tiltC P d (g ^ 2) := by rw [← hC]; positivity
    have hgl : g < 1 := by
      by_contra! h5
      have h6 : 1 ≤ g ^ 2 := one_le_pow₀ h5
      have h7 : (1 / P + -d / P) * (g ^ 2 - 1) ≤ 1 := by
        have h8 : (1 / P + -d / P) * (g ^ 2 - 1) = (1 - d) * (g ^ 2 - 1) / P := by ring
        rw [h8, div_le_one hP0]
        have := mul_nonneg (by linarith : 0 ≤ d) (sub_nonneg.2 h6)
        linarith
      have h8 : p ≤ 0 := by
        rw [h3]; exact mul_nonpos_of_nonneg_of_nonpos hΛ.le (by linarith)
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h8
      linarith
    have hs1 : g ^ 2 ≤ 1 := pow_le_one₀ hg hgl.le
    have hg58 : g ≤ 5 / 8 := by
      by_contra! h5
      have h6 := pow_le_pow_left₀ (by norm_num) h5.le 2
      exact absurd hC0 (tiltC_neg hd hd1 hP (by linarith) hs1).le.not_gt
    have hG := tilt_far hd hd1 hP hg hg58
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - g ^ 2 := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; exact sub_nonneg.2 hs1
    have hwg : 1 - g ≤ w := by
      have := mul_nonneg hg (sub_nonneg.2 hgl.le)
      rw [hw]; linarith
    have hw1 : w ≤ 1 := by rw [hw]; linarith [sq_nonneg g]
    have hu : g ^ 2 - 1 = -w := by rw [hw]; ring
    -- `Λ (1 - a u) (1 - b u) ≥ w`
    obtain ⟨L, hL⟩ : ∃ L, L = Λ * ((1 - 1 / P * (g ^ 2 - 1)) * (1 - -d / P * (g ^ 2 - 1))) := ⟨_, rfl⟩
    have hLw : w ≤ L := by
      have h5 : L - w = (1 - w) * (P ^ 2 + d * w) / ((1 + P) * (P - d)) := by
        rw [hL, hΛe, hu]; field_simp; ring
      have : 0 ≤ (1 - w) * (P ^ 2 + d * w) / ((1 + P) * (P - d)) := by
        have := sub_nonneg.2 hw1
        have : 0 ≤ d := by linarith
        positivity
      linarith
    have hfar := far Λ (1 / P) (-d / P) (g ^ 2 - 1) D
    rw [← h3, ← hL] at hfar
    have hΛD : 0 ≤ Λ * (1 - D) ^ 2 := by positivity
    have hsp : g ^ 2 - 1 - g ^ 2 * p = -c := by rw [hc]; ring
    unfold gain₀ gain₁
    rw [hsp]
    constructor
    · have := mul_pos he hc0
      linarith
    · rcases tilt_second (g := g) hc0.le he hv hM with h5 | h5
      · rcases le_or_gt D (1 / P * (g ^ 2 - 1)) with h6 | h6
        · have h7 : 0 < 1 - 1 / P * (g ^ 2 - 1) := by
            rw [hu]
            have : 0 ≤ 1 / P * w := by positivity
            linarith
          have h8 : Λ * (1 - 1 / P * (g ^ 2 - 1)) ^ 2 ≤ Λ * (1 - D) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7.le (by linarith) 2) hΛ.le
          have h9 : w ^ 2 < Λ * (1 - 1 / P * (g ^ 2 - 1)) ^ 2 := by
            have e1 : Λ * (1 - 1 / P * (g ^ 2 - 1)) ^ 2 = (P + w) ^ 2 / ((1 + P) * (P - d)) := by
              rw [hΛe, hu]; field_simp; ring
            rw [e1, lt_div_iff₀ (by positivity)]
            have e2 : w * (1 + P) ≤ P + w := by
              have := mul_nonneg hP0.le (sub_nonneg.2 hw1)
              linarith
            have e3 := pow_le_pow_left₀ (by positivity) e2 2
            have e4 : 0 < w := by linarith
            have e5 : 0 < w ^ 2 * (1 + P) * (1 + d) := by
              have : 0 < 1 + d := by linarith
              positivity
            linarith
          have h10 : (1 - g) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hwg 2
          have h11 := mul_nonneg hc0.le hM0
          linarith
        · have h7 := mul_le_mul_of_nonneg_left (hDM h6) hc0.le
          have h8 : 0 < c * (1 - 1 / P * (g ^ 2 - 1)) + L - w - (1 - g) ^ 2 := by
            have e1 : c * (1 - 1 / P * (g ^ 2 - 1)) + L - w - (1 - g) ^ 2
                = (tiltC P d (g ^ 2) * (P + (1 - g ^ 2))
                  + P * (P + (1 - g ^ 2)) * (P - d * (1 - g ^ 2))
                  - (1 - g ^ 2 + (1 - g) ^ 2) * P * (1 + P) * (P - d))
                  / (P * (1 + P) * (P - d)) := by
              rw [← hC, hL, hΛe, hw]; field_simp; ring
            rw [e1]; positivity
          linarith
      · have : 0 < w := by linarith
        linarith
  · have hg0 : 0 < g := lt_of_le_of_ne hg fun h => by rw [← h] at h2; norm_num at h2
    have h5 : tiltC P d (g ^ 2) ≤ 0 := by
      rw [← hC]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h6 : 4 / 7 ≤ g := by
      by_contra! h7
      have h8 := pow_le_pow_left₀ hg h7.le 2
      exact absurd (tiltC_pos hd hd1 hP (sq_nonneg g) (by linarith)) h5.not_gt
    exact gain_arc he hv h3 (arc hΛ hg0 hg1 h3 (hΛe ▸ tilt_arc hd hd1 hP h6 hgP))

end SIRS.VaccinatedStages
