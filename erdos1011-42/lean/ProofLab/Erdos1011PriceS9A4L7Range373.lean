import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range373Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 6, 4, 42⟩,
  ⟨373, 4, 6, 2, 40⟩,
  ⟨373, 5, 6, 4, 66⟩,
  ⟨373, 16, 6, 4, 42⟩,
  ⟨373, 17, 6, 6, 66⟩,
  ⟨373, 20, 6, 4, 66⟩,
  ⟨373, 21, 6, 6, 80⟩,
  ⟨373, 32, 6, 6, 42⟩,
  ⟨373, 33, 6, 6, 68⟩,
  ⟨373, 36, 6, 6, 66⟩,
  ⟨373, 37, 4, 6, 82⟩,
  ⟨373, 64, 6, 6, 42⟩,
  ⟨373, 68, 6, 6, 66⟩,
  ⟨373, 80, 6, 6, 68⟩,
  ⟨373, 84, 4, 6, 82⟩,
  ⟨373, 256, 6, 6, 42⟩,
  ⟨373, 257, 6, 6, 68⟩,
  ⟨373, 260, 6, 6, 66⟩,
  ⟨373, 261, 4, 6, 82⟩,
  ⟨373, 272, 6, 6, 68⟩,
  ⟨373, 273, 4, 8, 80⟩,
  ⟨373, 276, 4, 6, 82⟩,
  ⟨373, 277, 4, 8, 84⟩,
  ⟨373, 288, 4, 8, 62⟩,
  ⟨373, 289, 4, 8, 72⟩,
  ⟨373, 292, 4, 8, 74⟩,
  ⟨373, 293, 4, 8, 76⟩,
  ⟨373, 320, 4, 8, 62⟩,
  ⟨373, 324, 4, 8, 74⟩,
  ⟨373, 336, 4, 8, 72⟩,
  ⟨373, 340, 4, 8, 76⟩,
  ⟨374, 2, 6, 4, 40⟩,
  ⟨374, 4, 6, 4, 40⟩,
  ⟨374, 16, 6, 4, 40⟩,
  ⟨374, 18, 6, 6, 64⟩,
  ⟨374, 20, 6, 6, 66⟩,
  ⟨374, 32, 6, 6, 40⟩,
  ⟨374, 34, 4, 6, 64⟩,
  ⟨374, 36, 4, 6, 64⟩,
  ⟨374, 64, 6, 4, 40⟩,
  ⟨374, 66, 6, 6, 66⟩,
  ⟨374, 68, 6, 6, 64⟩,
  ⟨374, 80, 6, 6, 64⟩,
  ⟨374, 82, 4, 6, 80⟩,
  ⟨374, 84, 4, 6, 80⟩,
  ⟨374, 256, 6, 6, 40⟩,
  ⟨374, 258, 4, 6, 64⟩,
  ⟨374, 260, 4, 6, 64⟩,
  ⟨374, 272, 4, 6, 64⟩,
  ⟨374, 274, 4, 8, 74⟩,
  ⟨374, 276, 4, 8, 74⟩,
  ⟨374, 288, 4, 8, 56⟩,
  ⟨374, 290, 4, 8, 66⟩,
  ⟨374, 292, 4, 8, 66⟩,
  ⟨374, 320, 4, 6, 64⟩,
  ⟨374, 322, 4, 8, 74⟩,
  ⟨374, 324, 4, 8, 74⟩,
  ⟨374, 336, 4, 8, 74⟩,
  ⟨374, 338, 4, 8, 76⟩,
  ⟨374, 340, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L7Range373Keys : erdos1011PriceS9A4L7Range373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range373Domain 373 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range373Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range373Keys erdos1011PriceS9A4L7Range373Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range373
