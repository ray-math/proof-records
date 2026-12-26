import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range341Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range341Table : List Erdos1011PriceWitness := [
  ⟨341, 1, 8, 8, 40⟩,
  ⟨341, 4, 8, 6, 40⟩,
  ⟨341, 5, 8, 8, 64⟩,
  ⟨341, 16, 8, 8, 40⟩,
  ⟨341, 20, 8, 8, 64⟩,
  ⟨341, 64, 8, 8, 40⟩,
  ⟨341, 65, 8, 8, 64⟩,
  ⟨341, 68, 8, 8, 64⟩,
  ⟨341, 69, 8, 8, 72⟩,
  ⟨341, 80, 8, 8, 64⟩,
  ⟨341, 84, 8, 8, 72⟩,
  ⟨341, 256, 8, 8, 40⟩,
  ⟨341, 257, 8, 8, 64⟩,
  ⟨341, 260, 8, 8, 64⟩,
  ⟨341, 261, 8, 8, 72⟩,
  ⟨341, 272, 8, 8, 64⟩,
  ⟨341, 276, 8, 8, 72⟩,
  ⟨341, 320, 8, 8, 64⟩,
  ⟨341, 321, 6, 8, 70⟩,
  ⟨341, 324, 8, 8, 72⟩,
  ⟨341, 325, 6, 8, 64⟩,
  ⟨341, 336, 6, 8, 70⟩,
  ⟨341, 340, 6, 8, 64⟩,
  ⟨342, 2, 8, 8, 40⟩,
  ⟨342, 4, 8, 8, 40⟩,
  ⟨342, 16, 8, 6, 40⟩,
  ⟨342, 18, 8, 8, 64⟩,
  ⟨342, 20, 8, 8, 64⟩,
  ⟨342, 64, 8, 8, 40⟩,
  ⟨342, 66, 8, 8, 64⟩,
  ⟨342, 68, 8, 8, 64⟩,
  ⟨342, 80, 8, 8, 64⟩,
  ⟨342, 82, 8, 8, 72⟩,
  ⟨342, 84, 8, 8, 72⟩,
  ⟨342, 256, 8, 8, 40⟩,
  ⟨342, 258, 8, 8, 64⟩,
  ⟨342, 260, 8, 8, 64⟩,
  ⟨342, 272, 8, 8, 64⟩,
  ⟨342, 274, 8, 8, 72⟩,
  ⟨342, 276, 8, 8, 72⟩,
  ⟨342, 320, 8, 8, 64⟩,
  ⟨342, 322, 6, 8, 70⟩,
  ⟨342, 324, 6, 8, 70⟩,
  ⟨342, 336, 8, 8, 72⟩,
  ⟨342, 338, 6, 8, 64⟩,
  ⟨342, 340, 6, 8, 64⟩,
  ⟨343, 1, 8, 8, 48⟩,
  ⟨343, 2, 8, 8, 48⟩,
  ⟨343, 4, 8, 6, 48⟩,
  ⟨343, 5, 8, 8, 80⟩,
  ⟨343, 16, 8, 6, 48⟩,
  ⟨343, 18, 8, 8, 80⟩,
  ⟨343, 20, 8, 8, 80⟩,
  ⟨343, 64, 8, 8, 48⟩,
  ⟨343, 65, 8, 8, 80⟩,
  ⟨343, 66, 8, 8, 80⟩,
  ⟨343, 68, 8, 8, 80⟩,
  ⟨343, 69, 6, 8, 96⟩,
  ⟨343, 80, 8, 8, 80⟩,
  ⟨343, 82, 6, 8, 96⟩,
  ⟨343, 84, 8, 8, 96⟩,
  ⟨343, 256, 8, 8, 48⟩,
  ⟨343, 257, 8, 8, 80⟩,
  ⟨343, 258, 8, 8, 80⟩,
  ⟨343, 260, 8, 8, 80⟩,
  ⟨343, 261, 6, 8, 96⟩,
  ⟨343, 272, 8, 8, 80⟩,
  ⟨343, 274, 6, 8, 96⟩,
  ⟨343, 276, 8, 8, 96⟩,
  ⟨343, 320, 8, 8, 80⟩,
  ⟨343, 321, 6, 8, 90⟩,
  ⟨343, 322, 6, 8, 90⟩,
  ⟨343, 324, 6, 8, 96⟩,
  ⟨343, 325, 6, 8, 90⟩,
  ⟨343, 336, 6, 8, 96⟩,
  ⟨343, 338, 6, 8, 90⟩,
  ⟨343, 340, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range341Keys : erdos1011PriceS10A4L5Range341Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range341Domain 341 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range341Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range341Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range341 {R J : Nat}
    (hR : 341 ≤ R ∧ R < 344) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range341Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range341Keys erdos1011PriceS10A4L5Range341Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range341
