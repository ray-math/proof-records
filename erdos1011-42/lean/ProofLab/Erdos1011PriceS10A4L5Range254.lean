import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range254Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 6, 4, 52⟩,
  ⟨254, 4, 6, 6, 52⟩,
  ⟨254, 8, 6, 6, 52⟩,
  ⟨254, 10, 6, 6, 84⟩,
  ⟨254, 16, 6, 4, 52⟩,
  ⟨254, 18, 6, 6, 84⟩,
  ⟨254, 20, 6, 6, 84⟩,
  ⟨254, 32, 6, 6, 52⟩,
  ⟨254, 34, 6, 6, 84⟩,
  ⟨254, 36, 6, 8, 82⟩,
  ⟨254, 40, 6, 8, 82⟩,
  ⟨254, 42, 6, 8, 102⟩,
  ⟨254, 48, 6, 6, 84⟩,
  ⟨254, 50, 6, 8, 104⟩,
  ⟨254, 52, 6, 8, 102⟩,
  ⟨254, 64, 6, 6, 52⟩,
  ⟨254, 66, 6, 6, 84⟩,
  ⟨254, 68, 6, 8, 82⟩,
  ⟨254, 72, 6, 8, 82⟩,
  ⟨254, 74, 6, 8, 102⟩,
  ⟨254, 80, 6, 6, 84⟩,
  ⟨254, 82, 6, 8, 104⟩,
  ⟨254, 84, 6, 8, 102⟩,
  ⟨254, 96, 6, 8, 82⟩,
  ⟨254, 98, 6, 8, 102⟩,
  ⟨254, 100, 4, 8, 96⟩,
  ⟨254, 104, 4, 8, 96⟩,
  ⟨254, 106, 4, 8, 102⟩,
  ⟨254, 112, 6, 8, 102⟩,
  ⟨254, 114, 4, 8, 110⟩,
  ⟨254, 116, 4, 8, 102⟩,
  ⟨254, 128, 6, 6, 52⟩,
  ⟨254, 130, 6, 6, 84⟩,
  ⟨254, 132, 6, 8, 82⟩,
  ⟨254, 136, 6, 8, 82⟩,
  ⟨254, 138, 6, 8, 102⟩,
  ⟨254, 144, 6, 6, 84⟩,
  ⟨254, 146, 6, 8, 104⟩,
  ⟨254, 148, 6, 8, 102⟩,
  ⟨254, 160, 6, 8, 82⟩,
  ⟨254, 162, 6, 8, 102⟩,
  ⟨254, 164, 4, 8, 96⟩,
  ⟨254, 168, 4, 8, 96⟩,
  ⟨254, 170, 4, 8, 102⟩,
  ⟨254, 176, 6, 8, 102⟩,
  ⟨254, 178, 4, 8, 110⟩,
  ⟨254, 180, 4, 8, 102⟩,
  ⟨254, 192, 6, 8, 82⟩,
  ⟨254, 194, 6, 8, 102⟩,
  ⟨254, 196, 4, 8, 96⟩,
  ⟨254, 200, 4, 8, 96⟩,
  ⟨254, 202, 4, 8, 102⟩,
  ⟨254, 208, 6, 8, 102⟩,
  ⟨254, 210, 4, 8, 110⟩,
  ⟨254, 212, 4, 8, 102⟩,
  ⟨254, 224, 4, 8, 96⟩,
  ⟨254, 226, 4, 8, 102⟩,
  ⟨254, 228, 4, 8, 94⟩,
  ⟨254, 232, 4, 8, 94⟩,
  ⟨254, 240, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range254Keys : erdos1011PriceS10A4L5Range254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range254Domain 254 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range254Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range254Keys erdos1011PriceS10A4L5Range254Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range254
