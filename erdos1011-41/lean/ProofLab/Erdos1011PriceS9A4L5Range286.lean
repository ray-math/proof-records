import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range286Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range286Table : List Erdos1011PriceWitness := [
  ⟨286, 2, 8, 6, 40⟩,
  ⟨286, 4, 8, 8, 40⟩,
  ⟨286, 8, 8, 8, 40⟩,
  ⟨286, 10, 8, 8, 64⟩,
  ⟨286, 16, 8, 6, 40⟩,
  ⟨286, 18, 8, 8, 64⟩,
  ⟨286, 20, 8, 8, 64⟩,
  ⟨286, 256, 8, 8, 40⟩,
  ⟨286, 258, 8, 8, 64⟩,
  ⟨286, 260, 6, 8, 64⟩,
  ⟨286, 264, 6, 8, 64⟩,
  ⟨286, 266, 6, 8, 70⟩,
  ⟨286, 272, 8, 8, 64⟩,
  ⟨286, 274, 8, 8, 72⟩,
  ⟨286, 276, 6, 8, 70⟩,
  ⟨287, 1, 6, 6, 48⟩,
  ⟨287, 2, 6, 6, 48⟩,
  ⟨287, 4, 6, 6, 48⟩,
  ⟨287, 5, 6, 8, 72⟩,
  ⟨287, 8, 6, 6, 48⟩,
  ⟨287, 9, 6, 8, 72⟩,
  ⟨287, 10, 6, 8, 72⟩,
  ⟨287, 16, 6, 6, 48⟩,
  ⟨287, 18, 6, 8, 72⟩,
  ⟨287, 20, 6, 8, 72⟩,
  ⟨287, 256, 6, 6, 48⟩,
  ⟨287, 257, 6, 8, 72⟩,
  ⟨287, 258, 6, 8, 72⟩,
  ⟨287, 260, 6, 8, 72⟩,
  ⟨287, 261, 6, 8, 84⟩,
  ⟨287, 264, 6, 8, 72⟩,
  ⟨287, 265, 6, 8, 84⟩,
  ⟨287, 266, 6, 8, 84⟩,
  ⟨287, 272, 6, 8, 72⟩,
  ⟨287, 274, 6, 8, 84⟩,
  ⟨287, 276, 6, 8, 84⟩,
  ⟨288, 32, 8, 8, 16⟩,
  ⟨288, 256, 8, 8, 16⟩,
  ⟨288, 288, 0, 8, 16⟩,
  ⟨289, 1, 8, 8, 24⟩,
  ⟨289, 32, 8, 8, 24⟩,
  ⟨289, 33, 8, 8, 32⟩,
  ⟨289, 256, 8, 8, 24⟩,
  ⟨289, 257, 8, 8, 32⟩,
  ⟨289, 288, 6, 8, 32⟩,
  ⟨289, 289, 0, 8, 24⟩,
  ⟨290, 2, 8, 8, 24⟩,
  ⟨290, 32, 8, 8, 24⟩,
  ⟨290, 34, 8, 8, 32⟩,
  ⟨290, 256, 8, 8, 24⟩,
  ⟨290, 258, 8, 8, 32⟩,
  ⟨290, 288, 6, 8, 32⟩,
  ⟨290, 290, 0, 8, 24⟩,
  ⟨291, 1, 8, 8, 32⟩,
  ⟨291, 2, 8, 8, 32⟩,
  ⟨291, 32, 8, 8, 32⟩,
  ⟨291, 33, 8, 8, 48⟩,
  ⟨291, 34, 8, 8, 48⟩,
  ⟨291, 256, 8, 8, 32⟩,
  ⟨291, 257, 8, 8, 48⟩,
  ⟨291, 258, 8, 8, 48⟩,
  ⟨291, 288, 6, 8, 48⟩,
  ⟨291, 289, 6, 8, 46⟩,
  ⟨291, 290, 6, 8, 46⟩,
  ⟨292, 4, 8, 8, 24⟩,
  ⟨292, 32, 8, 8, 24⟩,
  ⟨292, 36, 8, 8, 32⟩,
  ⟨292, 256, 8, 8, 24⟩,
  ⟨292, 260, 8, 8, 32⟩,
  ⟨292, 288, 6, 8, 32⟩,
  ⟨292, 292, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L5Range286Keys : erdos1011PriceS9A4L5Range286Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range286Domain 286 7 := by decide +kernel

theorem erdos1011PriceS9A4L5Range286Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range286Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range286 {R J : Nat}
    (hR : 286 ≤ R ∧ R < 293) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range286Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range286Keys erdos1011PriceS9A4L5Range286Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range286
