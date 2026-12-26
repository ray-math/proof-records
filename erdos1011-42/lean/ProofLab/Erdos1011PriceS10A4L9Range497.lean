import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range497Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range497Table : List Erdos1011PriceWitness := [
  ⟨497, 1, 6, 6, 44⟩,
  ⟨497, 16, 6, 6, 44⟩,
  ⟨497, 17, 6, 6, 70⟩,
  ⟨497, 32, 6, 6, 44⟩,
  ⟨497, 33, 6, 8, 70⟩,
  ⟨497, 64, 6, 6, 44⟩,
  ⟨497, 65, 6, 8, 70⟩,
  ⟨497, 80, 6, 8, 70⟩,
  ⟨497, 81, 6, 8, 84⟩,
  ⟨497, 128, 6, 6, 44⟩,
  ⟨497, 129, 6, 8, 70⟩,
  ⟨497, 144, 6, 8, 70⟩,
  ⟨497, 145, 6, 8, 84⟩,
  ⟨497, 160, 6, 8, 68⟩,
  ⟨497, 161, 6, 8, 82⟩,
  ⟨497, 256, 6, 6, 44⟩,
  ⟨497, 272, 6, 8, 70⟩,
  ⟨497, 288, 6, 8, 68⟩,
  ⟨497, 320, 6, 8, 68⟩,
  ⟨497, 336, 6, 8, 82⟩,
  ⟨498, 2, 8, 4, 46⟩,
  ⟨498, 16, 8, 6, 48⟩,
  ⟨498, 18, 6, 6, 74⟩,
  ⟨498, 32, 6, 8, 48⟩,
  ⟨498, 34, 6, 8, 74⟩,
  ⟨498, 64, 6, 8, 48⟩,
  ⟨498, 66, 6, 8, 74⟩,
  ⟨498, 80, 6, 8, 72⟩,
  ⟨498, 82, 6, 8, 86⟩,
  ⟨498, 128, 6, 8, 48⟩,
  ⟨498, 130, 6, 8, 74⟩,
  ⟨498, 144, 6, 8, 72⟩,
  ⟨498, 146, 6, 8, 86⟩,
  ⟨498, 160, 6, 8, 70⟩,
  ⟨498, 162, 6, 8, 84⟩,
  ⟨498, 256, 8, 6, 46⟩,
  ⟨498, 258, 6, 6, 76⟩,
  ⟨498, 272, 6, 6, 76⟩,
  ⟨498, 274, 6, 8, 90⟩,
  ⟨498, 288, 6, 8, 74⟩,
  ⟨498, 290, 6, 8, 88⟩,
  ⟨498, 320, 6, 8, 74⟩,
  ⟨498, 322, 6, 8, 88⟩,
  ⟨498, 336, 6, 8, 86⟩,
  ⟨498, 338, 6, 8, 88⟩,
  ⟨499, 1, 6, 6, 42⟩,
  ⟨499, 2, 6, 4, 42⟩,
  ⟨499, 16, 6, 4, 42⟩,
  ⟨499, 17, 4, 6, 72⟩,
  ⟨499, 18, 4, 6, 72⟩,
  ⟨499, 32, 6, 6, 42⟩,
  ⟨499, 33, 4, 6, 72⟩,
  ⟨499, 34, 4, 6, 72⟩,
  ⟨499, 64, 6, 6, 42⟩,
  ⟨499, 65, 4, 6, 72⟩,
  ⟨499, 66, 4, 6, 72⟩,
  ⟨499, 80, 4, 6, 72⟩,
  ⟨499, 81, 4, 8, 86⟩,
  ⟨499, 82, 4, 6, 88⟩,
  ⟨499, 128, 6, 6, 42⟩,
  ⟨499, 129, 4, 6, 72⟩,
  ⟨499, 130, 4, 6, 72⟩,
  ⟨499, 144, 4, 6, 72⟩,
  ⟨499, 145, 4, 8, 86⟩,
  ⟨499, 146, 4, 6, 88⟩,
  ⟨499, 160, 4, 6, 72⟩,
  ⟨499, 161, 4, 8, 84⟩,
  ⟨499, 162, 4, 8, 86⟩,
  ⟨499, 256, 6, 6, 42⟩,
  ⟨499, 258, 4, 6, 72⟩,
  ⟨499, 272, 4, 6, 72⟩,
  ⟨499, 274, 4, 6, 88⟩,
  ⟨499, 288, 4, 6, 72⟩,
  ⟨499, 290, 4, 8, 86⟩,
  ⟨499, 320, 4, 6, 72⟩,
  ⟨499, 322, 4, 8, 86⟩,
  ⟨499, 336, 4, 8, 86⟩,
  ⟨499, 338, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L9Range497Keys : erdos1011PriceS10A4L9Range497Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range497Domain 497 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range497Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range497Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range497 {R J : Nat}
    (hR : 497 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range497Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range497Keys erdos1011PriceS10A4L9Range497Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range497
