import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range221Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range221Table : List Erdos1011PriceWitness := [
  ⟨221, 1, 6, 4, 40⟩,
  ⟨221, 4, 6, 4, 40⟩,
  ⟨221, 5, 6, 6, 66⟩,
  ⟨221, 8, 6, 6, 40⟩,
  ⟨221, 9, 4, 6, 64⟩,
  ⟨221, 16, 6, 4, 40⟩,
  ⟨221, 17, 6, 6, 64⟩,
  ⟨221, 20, 6, 6, 64⟩,
  ⟨221, 21, 4, 6, 80⟩,
  ⟨221, 64, 6, 4, 40⟩,
  ⟨221, 68, 6, 6, 64⟩,
  ⟨221, 72, 4, 6, 64⟩,
  ⟨221, 80, 6, 6, 66⟩,
  ⟨221, 84, 4, 6, 80⟩,
  ⟨221, 128, 6, 6, 40⟩,
  ⟨221, 129, 4, 6, 64⟩,
  ⟨221, 132, 4, 6, 64⟩,
  ⟨221, 133, 4, 8, 74⟩,
  ⟨221, 136, 4, 8, 56⟩,
  ⟨221, 137, 4, 8, 66⟩,
  ⟨221, 144, 4, 6, 64⟩,
  ⟨221, 145, 4, 8, 74⟩,
  ⟨221, 148, 4, 8, 74⟩,
  ⟨221, 149, 4, 8, 76⟩,
  ⟨221, 192, 4, 6, 64⟩,
  ⟨221, 196, 4, 8, 74⟩,
  ⟨221, 200, 4, 8, 66⟩,
  ⟨221, 208, 4, 8, 74⟩,
  ⟨221, 212, 4, 8, 76⟩,
  ⟨222, 2, 6, 4, 42⟩,
  ⟨222, 4, 6, 6, 42⟩,
  ⟨222, 8, 6, 6, 42⟩,
  ⟨222, 10, 6, 6, 68⟩,
  ⟨222, 16, 6, 4, 42⟩,
  ⟨222, 18, 6, 6, 66⟩,
  ⟨222, 20, 6, 6, 68⟩,
  ⟨222, 64, 6, 2, 40⟩,
  ⟨222, 66, 6, 4, 66⟩,
  ⟨222, 68, 6, 6, 66⟩,
  ⟨222, 72, 6, 6, 66⟩,
  ⟨222, 74, 4, 6, 82⟩,
  ⟨222, 80, 6, 4, 66⟩,
  ⟨222, 82, 6, 6, 80⟩,
  ⟨222, 84, 4, 6, 82⟩,
  ⟨222, 128, 6, 6, 42⟩,
  ⟨222, 130, 6, 6, 68⟩,
  ⟨222, 132, 4, 8, 62⟩,
  ⟨222, 136, 4, 8, 62⟩,
  ⟨222, 138, 4, 8, 72⟩,
  ⟨222, 144, 6, 6, 68⟩,
  ⟨222, 146, 4, 8, 80⟩,
  ⟨222, 148, 4, 8, 72⟩,
  ⟨222, 192, 6, 6, 66⟩,
  ⟨222, 194, 4, 6, 82⟩,
  ⟨222, 196, 4, 8, 74⟩,
  ⟨222, 200, 4, 8, 74⟩,
  ⟨222, 202, 4, 8, 76⟩,
  ⟨222, 208, 4, 6, 82⟩,
  ⟨222, 210, 4, 8, 84⟩,
  ⟨222, 212, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L7Range221Keys : erdos1011PriceS9A4L7Range221Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range221Domain 221 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range221Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range221Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range221 {R J : Nat}
    (hR : 221 ≤ R ∧ R < 223) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range221Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range221Keys erdos1011PriceS9A4L7Range221Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range221
