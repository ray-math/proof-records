import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range285Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range285Table : List Erdos1011PriceWitness := [
  ⟨285, 1, 8, 6, 40⟩,
  ⟨285, 4, 8, 8, 40⟩,
  ⟨285, 5, 8, 8, 64⟩,
  ⟨285, 8, 8, 8, 40⟩,
  ⟨285, 9, 8, 8, 64⟩,
  ⟨285, 16, 8, 8, 40⟩,
  ⟨285, 17, 8, 8, 64⟩,
  ⟨285, 20, 8, 8, 64⟩,
  ⟨285, 21, 8, 8, 72⟩,
  ⟨285, 256, 8, 8, 40⟩,
  ⟨285, 257, 8, 8, 64⟩,
  ⟨285, 260, 8, 8, 64⟩,
  ⟨285, 261, 8, 8, 72⟩,
  ⟨285, 264, 8, 8, 64⟩,
  ⟨285, 265, 6, 8, 72⟩,
  ⟨285, 272, 8, 8, 64⟩,
  ⟨285, 273, 8, 8, 72⟩,
  ⟨285, 276, 8, 8, 72⟩,
  ⟨285, 277, 8, 8, 64⟩,
  ⟨286, 2, 8, 8, 40⟩,
  ⟨286, 4, 8, 8, 40⟩,
  ⟨286, 8, 8, 8, 40⟩,
  ⟨286, 10, 8, 8, 64⟩,
  ⟨286, 16, 8, 8, 40⟩,
  ⟨286, 18, 8, 8, 64⟩,
  ⟨286, 20, 8, 8, 64⟩,
  ⟨286, 256, 8, 8, 40⟩,
  ⟨286, 258, 8, 8, 64⟩,
  ⟨286, 260, 8, 8, 64⟩,
  ⟨286, 264, 8, 8, 64⟩,
  ⟨286, 266, 8, 8, 72⟩,
  ⟨286, 272, 8, 8, 64⟩,
  ⟨286, 274, 8, 8, 72⟩,
  ⟨286, 276, 8, 8, 72⟩,
  ⟨287, 1, 8, 6, 48⟩,
  ⟨287, 2, 8, 8, 48⟩,
  ⟨287, 4, 8, 8, 48⟩,
  ⟨287, 5, 6, 8, 78⟩,
  ⟨287, 8, 8, 8, 48⟩,
  ⟨287, 9, 6, 8, 78⟩,
  ⟨287, 10, 6, 8, 76⟩,
  ⟨287, 16, 8, 6, 48⟩,
  ⟨287, 17, 6, 8, 80⟩,
  ⟨287, 18, 6, 8, 78⟩,
  ⟨287, 20, 6, 8, 78⟩,
  ⟨287, 21, 6, 8, 90⟩,
  ⟨287, 256, 8, 8, 48⟩,
  ⟨287, 257, 6, 8, 78⟩,
  ⟨287, 258, 6, 8, 76⟩,
  ⟨287, 260, 6, 8, 76⟩,
  ⟨287, 261, 6, 8, 88⟩,
  ⟨287, 264, 6, 8, 76⟩,
  ⟨287, 265, 6, 8, 88⟩,
  ⟨287, 266, 6, 8, 86⟩,
  ⟨287, 272, 6, 8, 78⟩,
  ⟨287, 273, 6, 8, 90⟩,
  ⟨287, 274, 6, 8, 88⟩,
  ⟨287, 276, 6, 8, 88⟩,
  ⟨287, 277, 6, 8, 88⟩,
  ⟨288, 32, 8, 8, 16⟩,
  ⟨288, 256, 8, 8, 16⟩,
  ⟨288, 288, 0, 8, 16⟩,
  ⟨289, 1, 8, 8, 24⟩,
  ⟨289, 32, 8, 8, 24⟩,
  ⟨289, 33, 8, 8, 32⟩,
  ⟨289, 256, 8, 8, 24⟩,
  ⟨289, 257, 8, 8, 32⟩,
  ⟨289, 288, 8, 8, 32⟩,
  ⟨289, 289, 0, 8, 24⟩,
  ⟨290, 2, 8, 8, 24⟩,
  ⟨290, 32, 8, 8, 24⟩,
  ⟨290, 34, 8, 8, 32⟩,
  ⟨290, 256, 8, 8, 24⟩,
  ⟨290, 258, 8, 8, 32⟩,
  ⟨290, 288, 8, 8, 32⟩,
  ⟨290, 290, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range285Keys : erdos1011PriceS10A4L7Range285Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range285Domain 285 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range285Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range285Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range285 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 291) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range285Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range285Keys erdos1011PriceS10A4L7Range285Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range285
