module

public import SIRS.Unordered.Counterexample.CertificateData.MatrixEnd
public import SIRS.Unordered.Counterexample.CertificateData.MatrixOk
public import SIRS.Unordered.Counterexample.CertificateData.Links
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk0
public import SIRS.Unordered.Counterexample.CertificateData.VarOk0
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk1
public import SIRS.Unordered.Counterexample.CertificateData.VarOk1
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk2
public import SIRS.Unordered.Counterexample.CertificateData.VarOk2
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk3
public import SIRS.Unordered.Counterexample.CertificateData.VarOk3
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk4
public import SIRS.Unordered.Counterexample.CertificateData.VarOk4
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk5
public import SIRS.Unordered.Counterexample.CertificateData.VarOk5
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk6
public import SIRS.Unordered.Counterexample.CertificateData.VarOk6
public import SIRS.Unordered.Counterexample.CertificateData.WaveOk7
public import SIRS.Unordered.Counterexample.CertificateData.VarOk7

/-!
# The certificate exists

`exists_certificate` joins the checks of the kernel (`WaveOk`, `VarOk`, `Links`, `MatrixOk`) with the proofs of
what they say (`Fields`, `MatrixEnd`).
-/

@[expose] public section

namespace SIRS.Unified.Unordered.Counterexample

open Cert

namespace Cert

/-- The derivative at the start of piece `k`. -/
def starts : ℕ → List (ℕ × ℕ)
  | 0 => start
  | 1 => start1
  | 2 => start2
  | 3 => start3
  | 4 => start4
  | 5 => start5
  | 6 => start6
  | 7 => start7
  | _ => start8

theorem waves_good : ∀ k, ∀ i ∈ waves k, i.Good := by
  have h : ∀ l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ), ∀ i ∈ l.map item, i.Good := fun l i hi => by
    obtain ⟨N, -, rfl⟩ := List.mem_map.1 hi; exact item_good N
  intro k
  unfold waves
  split <;> exact h _

def data : Data where
  l := waves
  S := starts
  good k _ := waves_good k
  len := waves_len
  wave
    | 0, _ => wave_ok0
    | 1, _ => wave_ok1
    | 2, _ => wave_ok2
    | 3, _ => wave_ok3
    | 4, _ => wave_ok4
    | 5, _ => wave_ok5
    | 6, _ => wave_ok6
    | 7, _ => wave_ok7
    | k + 8, h => absurd h (by omega)
  var
    | 0, _ => var_ok0
    | 1, _ => var_ok1
    | 2, _ => var_ok2
    | 3, _ => var_ok3
    | 4, _ => var_ok4
    | 5, _ => var_ok5
    | 6, _ => var_ok6
    | 7, _ => var_ok7
    | k + 8, h => absurd h (by omega)
  link := waves_link
  close := waves_close
  S_start := rfl
  S_end s hs := by simpa using List.all_eq_true.1 end_digits s hs

theorem inverse_len : (inverse0 ++ inverse1 ++ inverse2 ++ inverse3).length = 200 := by decide +kernel

end Cert

/-- **The numerical facts about the limit model hold**: on the ring of `200` pairs there is a certificate. -/
theorem exists_certificate : Nonempty (Certificate (Fin 200) prev) :=
  have hA := data.A_inv inverse_len matrix_ok speeds_ok
  ⟨{  τ := tau
      z := data.zC
      q := data.qC
      z' := data.zC'
      q' := data.qC'
      V := data.VC
      V' := data.VC'
      ℓ := phase
      A := mA (mitems (inverse0 ++ inverse1 ++ inverse2 ++ inverse3) start8) inverseEnd
      τ_near := Facts.tau_near
      z_cont := data.zC_cont
      q_cont := data.qC_cont
      V_cont := data.VC_cont
      z_deriv := fun _ hs => data.zC_deriv hs
      q_deriv := fun _ hs => data.qC_deriv hs
      V_deriv := fun _ hs => data.VC_deriv hs
      range := fun _ hs => data.in_range hs
      z_defect := fun _ hs => data.z_defect hs
      q_defect := fun _ hs => data.q_defect hs
      z_close := data.z_close
      q_close := data.q_close
      speed := fun _ hs => data.speed hs
      rate := fun _ hs => data.growth_rate hs
      V_zero := data.VC_zero
      V_le := fun _ hs => data.VC_le hs
      V_defect := fun _ hs => data.V_defect hs
      A_le := hA.1
      A_inv := hA.2
      not_const := by
        refine ⟨(197 : Fin 200), (64 : Fin 200), ?_⟩
        have h0 : (0 : ℕ) < 8 := by norm_num
        rw [(data.zC_ends _).2.1, (data.zC_ends _).2.1, Item.zf, Item.zf, cof_head (Data.itm_good (D := data) h0 _).z_len,
          cof_head (Data.itm_good (D := data) h0 _).z_len, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h : (101 : ℝ) * (((data.itm 0 (197 : Fin 200)).z.headD 0 : ℝ) - 2 ^ 71) ≤
            100 * (((data.itm 0 (64 : Fin 200)).z.headD 0 : ℝ) - 2 ^ 71) := by exact_mod_cast heads
        linarith }⟩

end SIRS.Unified.Unordered.Counterexample
