import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range283Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range283Table : List Erdos1011PriceWitness := [
  ⟨283, 1, 8, 8, 40⟩,
  ⟨283, 2, 8, 6, 40⟩,
  ⟨283, 8, 8, 6, 40⟩,
  ⟨283, 9, 6, 8, 62⟩,
  ⟨283, 10, 8, 8, 64⟩,
  ⟨283, 16, 8, 8, 40⟩,
  ⟨283, 17, 6, 8, 60⟩,
  ⟨283, 18, 8, 8, 64⟩,
  ⟨283, 256, 8, 8, 40⟩,
  ⟨283, 258, 8, 8, 64⟩,
  ⟨283, 264, 8, 8, 64⟩,
  ⟨283, 266, 8, 8, 72⟩,
  ⟨283, 272, 8, 8, 64⟩,
  ⟨283, 274, 6, 8, 72⟩,
  ⟨284, 4, 8, 8, 32⟩,
  ⟨284, 8, 8, 8, 32⟩,
  ⟨284, 16, 8, 8, 32⟩,
  ⟨284, 20, 8, 8, 48⟩,
  ⟨284, 256, 8, 8, 32⟩,
  ⟨284, 260, 8, 8, 48⟩,
  ⟨284, 264, 8, 8, 48⟩,
  ⟨284, 272, 8, 8, 48⟩,
  ⟨284, 276, 8, 8, 48⟩,
  ⟨285, 1, 8, 6, 40⟩,
  ⟨285, 4, 8, 6, 40⟩,
  ⟨285, 5, 8, 8, 64⟩,
  ⟨285, 8, 8, 8, 40⟩,
  ⟨285, 9, 6, 8, 62⟩,
  ⟨285, 16, 8, 8, 40⟩,
  ⟨285, 17, 8, 8, 64⟩,
  ⟨285, 20, 8, 8, 64⟩,
  ⟨285, 21, 8, 8, 72⟩,
  ⟨285, 256, 8, 8, 40⟩,
  ⟨285, 260, 8, 8, 64⟩,
  ⟨285, 264, 6, 8, 60⟩,
  ⟨285, 272, 8, 8, 64⟩,
  ⟨285, 276, 6, 8, 72⟩,
  ⟨286, 2, 8, 6, 40⟩,
  ⟨286, 4, 8, 8, 40⟩,
  ⟨286, 8, 8, 8, 40⟩,
  ⟨286, 10, 8, 8, 64⟩,
  ⟨286, 16, 8, 8, 40⟩,
  ⟨286, 18, 8, 8, 64⟩,
  ⟨286, 20, 6, 8, 64⟩,
  ⟨286, 256, 8, 6, 38⟩,
  ⟨286, 258, 8, 8, 64⟩,
  ⟨286, 260, 8, 8, 64⟩,
  ⟨286, 264, 8, 8, 64⟩,
  ⟨286, 266, 8, 8, 72⟩,
  ⟨286, 272, 8, 8, 64⟩,
  ⟨286, 274, 8, 8, 72⟩,
  ⟨286, 276, 6, 8, 72⟩,
  ⟨287, 1, 6, 6, 44⟩,
  ⟨287, 2, 6, 6, 44⟩,
  ⟨287, 4, 6, 6, 44⟩,
  ⟨287, 5, 6, 8, 68⟩,
  ⟨287, 8, 6, 6, 44⟩,
  ⟨287, 9, 6, 8, 68⟩,
  ⟨287, 10, 6, 8, 68⟩,
  ⟨287, 16, 6, 6, 44⟩,
  ⟨287, 17, 6, 8, 70⟩,
  ⟨287, 18, 6, 8, 70⟩,
  ⟨287, 20, 6, 8, 70⟩,
  ⟨287, 21, 6, 8, 82⟩,
  ⟨287, 256, 6, 6, 44⟩,
  ⟨287, 258, 6, 8, 70⟩,
  ⟨287, 260, 6, 8, 70⟩,
  ⟨287, 264, 6, 8, 70⟩,
  ⟨287, 266, 6, 8, 82⟩,
  ⟨287, 272, 6, 6, 70⟩,
  ⟨287, 274, 6, 8, 84⟩,
  ⟨287, 276, 6, 8, 84⟩,
  ⟨288, 32, 8, 8, 16⟩,
  ⟨288, 256, 8, 8, 16⟩,
  ⟨288, 288, 0, 8, 16⟩,
  ⟨289, 1, 8, 8, 24⟩,
  ⟨289, 32, 8, 8, 24⟩,
  ⟨289, 33, 8, 8, 32⟩,
  ⟨289, 256, 8, 8, 24⟩,
  ⟨289, 288, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range283Keys : erdos1011PriceS10A4L9Range283Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range283Domain 283 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range283Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range283Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range283 {R J : Nat}
    (hR : 283 ≤ R ∧ R < 290) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range283Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range283Keys erdos1011PriceS10A4L9Range283Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range283
