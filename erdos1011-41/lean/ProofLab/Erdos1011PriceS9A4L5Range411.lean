import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range411Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range411Table : List Erdos1011PriceWitness := [
  ⟨411, 1, 6, 6, 44⟩,
  ⟨411, 2, 6, 4, 44⟩,
  ⟨411, 8, 6, 4, 44⟩,
  ⟨411, 9, 6, 6, 70⟩,
  ⟨411, 10, 6, 6, 70⟩,
  ⟨411, 16, 6, 6, 44⟩,
  ⟨411, 18, 6, 6, 70⟩,
  ⟨411, 128, 6, 6, 44⟩,
  ⟨411, 129, 6, 8, 68⟩,
  ⟨411, 130, 6, 6, 70⟩,
  ⟨411, 136, 6, 6, 70⟩,
  ⟨411, 137, 4, 8, 82⟩,
  ⟨411, 138, 6, 8, 84⟩,
  ⟨411, 144, 6, 8, 68⟩,
  ⟨411, 146, 4, 8, 82⟩,
  ⟨411, 256, 6, 6, 44⟩,
  ⟨411, 257, 6, 8, 68⟩,
  ⟨411, 258, 6, 6, 70⟩,
  ⟨411, 264, 6, 6, 70⟩,
  ⟨411, 265, 4, 8, 82⟩,
  ⟨411, 266, 6, 8, 84⟩,
  ⟨411, 272, 6, 8, 68⟩,
  ⟨411, 274, 4, 8, 82⟩,
  ⟨411, 384, 6, 8, 68⟩,
  ⟨411, 385, 4, 8, 74⟩,
  ⟨411, 386, 4, 8, 82⟩,
  ⟨411, 392, 4, 8, 82⟩,
  ⟨411, 393, 4, 8, 76⟩,
  ⟨411, 394, 4, 8, 84⟩,
  ⟨411, 400, 4, 8, 74⟩,
  ⟨411, 402, 4, 8, 76⟩,
  ⟨412, 4, 8, 6, 40⟩,
  ⟨412, 8, 8, 8, 40⟩,
  ⟨412, 16, 8, 6, 40⟩,
  ⟨412, 20, 6, 8, 64⟩,
  ⟨412, 128, 8, 8, 40⟩,
  ⟨412, 132, 6, 8, 62⟩,
  ⟨412, 136, 6, 8, 60⟩,
  ⟨412, 144, 6, 8, 62⟩,
  ⟨412, 148, 6, 8, 68⟩,
  ⟨412, 256, 8, 8, 40⟩,
  ⟨412, 260, 6, 8, 62⟩,
  ⟨412, 264, 6, 8, 60⟩,
  ⟨412, 272, 6, 8, 62⟩,
  ⟨412, 276, 6, 8, 68⟩,
  ⟨412, 384, 6, 8, 60⟩,
  ⟨412, 388, 6, 8, 66⟩,
  ⟨412, 392, 6, 8, 64⟩,
  ⟨412, 400, 6, 8, 66⟩,
  ⟨412, 404, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range411Keys : erdos1011PriceS9A4L5Range411Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range411Domain 411 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range411Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range411Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range411 {R J : Nat}
    (hR : 411 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range411Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range411Keys erdos1011PriceS9A4L5Range411Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range411
