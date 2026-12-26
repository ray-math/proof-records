import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range222Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 6, 4, 44⟩,
  ⟨222, 4, 6, 6, 44⟩,
  ⟨222, 8, 6, 6, 44⟩,
  ⟨222, 10, 6, 6, 70⟩,
  ⟨222, 16, 6, 4, 44⟩,
  ⟨222, 18, 6, 6, 70⟩,
  ⟨222, 20, 6, 6, 70⟩,
  ⟨222, 64, 6, 6, 44⟩,
  ⟨222, 66, 6, 6, 70⟩,
  ⟨222, 68, 6, 8, 68⟩,
  ⟨222, 72, 6, 8, 68⟩,
  ⟨222, 74, 4, 8, 82⟩,
  ⟨222, 80, 6, 6, 70⟩,
  ⟨222, 82, 6, 8, 84⟩,
  ⟨222, 84, 4, 8, 82⟩,
  ⟨222, 128, 6, 6, 44⟩,
  ⟨222, 130, 6, 6, 70⟩,
  ⟨222, 132, 6, 8, 68⟩,
  ⟨222, 136, 6, 8, 68⟩,
  ⟨222, 138, 4, 8, 82⟩,
  ⟨222, 144, 6, 6, 70⟩,
  ⟨222, 146, 6, 8, 84⟩,
  ⟨222, 148, 4, 8, 82⟩,
  ⟨222, 192, 6, 8, 68⟩,
  ⟨222, 194, 4, 8, 82⟩,
  ⟨222, 196, 4, 8, 74⟩,
  ⟨222, 200, 4, 8, 74⟩,
  ⟨222, 202, 4, 8, 76⟩,
  ⟨222, 208, 4, 8, 82⟩,
  ⟨222, 210, 4, 8, 84⟩,
  ⟨222, 212, 4, 8, 76⟩,
  ⟨223, 1, 4, 4, 42⟩,
  ⟨223, 2, 4, 4, 42⟩,
  ⟨223, 4, 4, 4, 42⟩,
  ⟨223, 5, 4, 6, 64⟩,
  ⟨223, 8, 4, 4, 42⟩,
  ⟨223, 9, 4, 6, 64⟩,
  ⟨223, 10, 4, 6, 64⟩,
  ⟨223, 16, 4, 4, 42⟩,
  ⟨223, 18, 4, 6, 64⟩,
  ⟨223, 20, 4, 6, 64⟩,
  ⟨223, 64, 4, 4, 42⟩,
  ⟨223, 65, 4, 6, 64⟩,
  ⟨223, 66, 4, 6, 64⟩,
  ⟨223, 68, 4, 6, 64⟩,
  ⟨223, 69, 4, 8, 80⟩,
  ⟨223, 72, 4, 6, 64⟩,
  ⟨223, 73, 4, 8, 80⟩,
  ⟨223, 74, 4, 8, 80⟩,
  ⟨223, 80, 4, 6, 64⟩,
  ⟨223, 82, 4, 8, 80⟩,
  ⟨223, 84, 4, 8, 80⟩,
  ⟨223, 128, 4, 4, 42⟩,
  ⟨223, 129, 4, 6, 64⟩,
  ⟨223, 130, 4, 6, 64⟩,
  ⟨223, 132, 4, 6, 64⟩,
  ⟨223, 133, 4, 8, 80⟩,
  ⟨223, 136, 4, 6, 64⟩,
  ⟨223, 137, 4, 8, 80⟩,
  ⟨223, 138, 4, 8, 80⟩,
  ⟨223, 144, 4, 6, 64⟩,
  ⟨223, 146, 4, 8, 80⟩,
  ⟨223, 148, 4, 8, 80⟩,
  ⟨223, 192, 4, 6, 64⟩,
  ⟨223, 193, 4, 8, 80⟩,
  ⟨223, 194, 4, 8, 80⟩,
  ⟨223, 196, 4, 8, 80⟩,
  ⟨223, 197, 4, 8, 86⟩,
  ⟨223, 200, 4, 8, 80⟩,
  ⟨223, 201, 4, 8, 86⟩,
  ⟨223, 202, 4, 8, 86⟩,
  ⟨223, 208, 4, 8, 80⟩,
  ⟨223, 210, 4, 8, 86⟩,
  ⟨223, 212, 4, 8, 86⟩]

theorem erdos1011PriceS9A4L5Range222Keys : erdos1011PriceS9A4L5Range222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range222Domain 222 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range222Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range222Keys erdos1011PriceS9A4L5Range222Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range222
