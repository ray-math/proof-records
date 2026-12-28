import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range340Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range340Table : List Erdos1011PriceWitness := [
  ⟨340, 4, 8, 8, 32⟩,
  ⟨340, 16, 8, 8, 32⟩,
  ⟨340, 20, 8, 8, 48⟩,
  ⟨340, 64, 8, 8, 32⟩,
  ⟨340, 68, 8, 8, 48⟩,
  ⟨340, 80, 8, 8, 48⟩,
  ⟨340, 84, 8, 8, 48⟩,
  ⟨340, 256, 8, 8, 32⟩,
  ⟨340, 260, 8, 8, 48⟩,
  ⟨340, 272, 8, 8, 48⟩,
  ⟨340, 276, 8, 8, 48⟩,
  ⟨340, 320, 8, 8, 48⟩,
  ⟨340, 324, 6, 8, 46⟩,
  ⟨340, 336, 8, 8, 48⟩,
  ⟨340, 340, 0, 8, 32⟩,
  ⟨341, 1, 8, 8, 40⟩,
  ⟨341, 4, 8, 6, 40⟩,
  ⟨341, 5, 8, 8, 64⟩,
  ⟨341, 16, 8, 6, 40⟩,
  ⟨341, 17, 8, 8, 64⟩,
  ⟨341, 20, 8, 8, 64⟩,
  ⟨341, 21, 8, 8, 72⟩,
  ⟨341, 64, 8, 8, 40⟩,
  ⟨341, 68, 8, 8, 64⟩,
  ⟨341, 80, 8, 8, 64⟩,
  ⟨341, 84, 8, 8, 72⟩,
  ⟨341, 256, 8, 8, 40⟩,
  ⟨341, 257, 6, 8, 64⟩,
  ⟨341, 260, 8, 8, 64⟩,
  ⟨341, 261, 6, 8, 70⟩,
  ⟨341, 272, 8, 8, 64⟩,
  ⟨341, 273, 6, 8, 70⟩,
  ⟨341, 276, 8, 8, 72⟩,
  ⟨341, 277, 6, 8, 64⟩,
  ⟨341, 320, 6, 8, 64⟩,
  ⟨341, 324, 6, 8, 70⟩,
  ⟨341, 336, 6, 8, 70⟩,
  ⟨341, 340, 6, 8, 64⟩,
  ⟨342, 2, 8, 8, 40⟩,
  ⟨342, 4, 8, 8, 40⟩,
  ⟨342, 16, 8, 6, 40⟩,
  ⟨342, 18, 8, 8, 64⟩,
  ⟨342, 20, 8, 8, 64⟩,
  ⟨342, 64, 8, 6, 40⟩,
  ⟨342, 66, 8, 8, 64⟩,
  ⟨342, 68, 8, 8, 64⟩,
  ⟨342, 80, 8, 8, 64⟩,
  ⟨342, 82, 8, 8, 72⟩,
  ⟨342, 84, 8, 8, 72⟩,
  ⟨342, 256, 8, 8, 40⟩,
  ⟨342, 258, 6, 8, 64⟩,
  ⟨342, 260, 6, 8, 64⟩,
  ⟨342, 272, 8, 8, 64⟩,
  ⟨342, 274, 6, 8, 70⟩,
  ⟨342, 276, 6, 8, 70⟩,
  ⟨342, 320, 8, 8, 64⟩,
  ⟨342, 322, 6, 8, 70⟩,
  ⟨342, 324, 6, 8, 70⟩,
  ⟨342, 336, 8, 8, 72⟩,
  ⟨342, 338, 6, 8, 64⟩,
  ⟨342, 340, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range340Keys : erdos1011PriceS10A4L7Range340Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range340Domain 340 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range340Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range340Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range340 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 343) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range340Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range340Keys erdos1011PriceS10A4L7Range340Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range340
