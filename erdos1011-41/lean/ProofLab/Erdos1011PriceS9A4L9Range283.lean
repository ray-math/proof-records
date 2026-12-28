import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range283Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range283Table : List Erdos1011PriceWitness := [
  ⟨283, 1, 6, 6, 32⟩,
  ⟨283, 2, 6, 4, 32⟩,
  ⟨283, 8, 6, 4, 32⟩,
  ⟨283, 9, 4, 6, 50⟩,
  ⟨283, 10, 6, 6, 52⟩,
  ⟨283, 16, 6, 6, 32⟩,
  ⟨283, 17, 4, 8, 48⟩,
  ⟨283, 18, 6, 6, 50⟩,
  ⟨283, 256, 6, 6, 32⟩,
  ⟨283, 258, 6, 6, 50⟩,
  ⟨283, 264, 6, 6, 50⟩,
  ⟨283, 266, 6, 6, 62⟩,
  ⟨283, 272, 6, 6, 52⟩,
  ⟨283, 274, 4, 6, 60⟩,
  ⟨284, 4, 6, 6, 30⟩,
  ⟨284, 8, 6, 8, 28⟩,
  ⟨284, 16, 6, 6, 30⟩,
  ⟨284, 20, 6, 8, 44⟩,
  ⟨284, 256, 6, 6, 30⟩,
  ⟨284, 260, 6, 6, 42⟩,
  ⟨284, 264, 6, 8, 42⟩,
  ⟨284, 272, 6, 6, 44⟩,
  ⟨284, 276, 6, 8, 46⟩,
  ⟨285, 1, 6, 4, 32⟩,
  ⟨285, 4, 6, 4, 32⟩,
  ⟨285, 5, 6, 6, 52⟩,
  ⟨285, 8, 6, 6, 32⟩,
  ⟨285, 9, 4, 6, 50⟩,
  ⟨285, 16, 6, 6, 32⟩,
  ⟨285, 17, 6, 6, 50⟩,
  ⟨285, 20, 6, 6, 50⟩,
  ⟨285, 21, 6, 6, 62⟩,
  ⟨285, 256, 6, 6, 32⟩,
  ⟨285, 260, 6, 6, 50⟩,
  ⟨285, 264, 4, 8, 48⟩,
  ⟨285, 272, 6, 6, 52⟩,
  ⟨285, 276, 4, 6, 60⟩,
  ⟨286, 2, 6, 4, 34⟩,
  ⟨286, 4, 6, 6, 34⟩,
  ⟨286, 8, 6, 6, 34⟩,
  ⟨286, 10, 6, 6, 54⟩,
  ⟨286, 16, 6, 6, 34⟩,
  ⟨286, 18, 6, 6, 52⟩,
  ⟨286, 20, 4, 8, 54⟩,
  ⟨286, 256, 6, 4, 32⟩,
  ⟨286, 258, 6, 6, 52⟩,
  ⟨286, 260, 6, 6, 52⟩,
  ⟨286, 264, 6, 6, 52⟩,
  ⟨286, 266, 6, 8, 62⟩,
  ⟨286, 272, 6, 6, 52⟩,
  ⟨286, 274, 6, 6, 60⟩,
  ⟨286, 276, 4, 8, 62⟩,
  ⟨287, 1, 4, 4, 32⟩,
  ⟨287, 2, 4, 4, 32⟩,
  ⟨287, 4, 4, 4, 32⟩,
  ⟨287, 5, 4, 6, 50⟩,
  ⟨287, 8, 4, 4, 32⟩,
  ⟨287, 9, 4, 6, 50⟩,
  ⟨287, 10, 4, 6, 50⟩,
  ⟨287, 16, 4, 4, 32⟩,
  ⟨287, 17, 4, 6, 50⟩,
  ⟨287, 18, 4, 6, 50⟩,
  ⟨287, 20, 4, 6, 50⟩,
  ⟨287, 21, 4, 6, 64⟩,
  ⟨287, 256, 4, 4, 32⟩,
  ⟨287, 258, 4, 6, 50⟩,
  ⟨287, 260, 4, 6, 50⟩,
  ⟨287, 264, 4, 6, 50⟩,
  ⟨287, 266, 4, 6, 64⟩,
  ⟨287, 272, 4, 4, 50⟩,
  ⟨287, 274, 4, 6, 62⟩,
  ⟨287, 276, 4, 6, 62⟩,
  ⟨288, 32, 8, 8, 16⟩,
  ⟨288, 256, 8, 8, 16⟩,
  ⟨288, 288, 0, 8, 16⟩,
  ⟨289, 1, 8, 8, 24⟩,
  ⟨289, 32, 8, 6, 24⟩,
  ⟨289, 33, 8, 8, 32⟩,
  ⟨289, 256, 8, 8, 24⟩,
  ⟨289, 288, 6, 8, 32⟩]

theorem erdos1011PriceS9A4L9Range283Keys : erdos1011PriceS9A4L9Range283Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range283Domain 283 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range283Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range283Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range283 {R J : Nat}
    (hR : 283 ≤ R ∧ R < 290) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range283Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range283Keys erdos1011PriceS9A4L9Range283Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range283
