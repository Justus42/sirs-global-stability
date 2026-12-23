module

public import SIRS.Unordered.Counterexample.CertificateData.WaveData0
public import SIRS.Unordered.Counterexample.CertificateData.WaveData1
public import SIRS.Unordered.Counterexample.CertificateData.WaveData2
public import SIRS.Unordered.Counterexample.CertificateData.WaveData3
public import SIRS.Unordered.Counterexample.CertificateData.WaveData4
public import SIRS.Unordered.Counterexample.CertificateData.WaveData5
public import SIRS.Unordered.Counterexample.CertificateData.WaveData6
public import SIRS.Unordered.Counterexample.CertificateData.WaveData7
public import SIRS.Unordered.Counterexample.CertificateData.Start8
public import SIRS.Unordered.Counterexample.CertificateData.InverseEnd

/-!
# The checks that compare pieces, and the lists by number
-/

@[expose] public section

namespace SIRS.Unified.Unordered.Counterexample.Cert

/-- The pairs on piece `k`. -/
def waves : ℕ → List Item
  | 0 => wave0.map item
  | 1 => wave1.map item
  | 2 => wave2.map item
  | 3 => wave3.map item
  | 4 => wave4.map item
  | 5 => wave5.map item
  | 6 => wave6.map item
  | _ => wave7.map item

theorem waves_len : ∀ k < 8, (waves k).length = 200 := by decide +kernel

theorem waves_link : ∀ k < 7, all2 linkOk (waves k) (waves (k + 1)) = true := by decide +kernel

theorem waves_close : goPrev closeOk (lastD (⟨[], [], [], [], [], []⟩, ⟨[], [], [], [], [], []⟩) ((waves 0).zip (waves 7)))
    ((waves 0).zip (waves 7)) = true := by decide +kernel

theorem end_digits : (start8.all fun s => digOk 104 39 30 s.1 && digOk 104 39 30 s.2) = true := by decide +kernel

theorem speeds_ok : goPrev speedOk (lastD (⟨[], [], [], [], [], []⟩, ⟨0, 0, 0, 0⟩) ((waves 7).zip speeds))
    ((waves 7).zip speeds) = true := by decide +kernel

/-- At the start `z` is smallest at pair `197` and largest at pair `64`. -/
theorem heads : 101 * ((((waves 0).getD 197 ⟨[], [], [], [], [], []⟩).z.headD 0 : ℤ) - 2 ^ 71) ≤
    100 * ((((waves 0).getD 64 ⟨[], [], [], [], [], []⟩).z.headD 0 : ℤ) - 2 ^ 71) := by decide +kernel

end SIRS.Unified.Unordered.Counterexample.Cert
