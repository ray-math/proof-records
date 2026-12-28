import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range247Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range247Table : List Erdos1011PriceWitness := [
  ⟨247, 1, 6, 6, 52⟩,
  ⟨247, 2, 6, 6, 52⟩,
  ⟨247, 4, 6, 4, 52⟩,
  ⟨247, 5, 6, 6, 84⟩,
  ⟨247, 16, 6, 4, 52⟩,
  ⟨247, 18, 6, 6, 84⟩,
  ⟨247, 20, 6, 6, 84⟩,
  ⟨247, 32, 6, 6, 52⟩,
  ⟨247, 33, 6, 8, 82⟩,
  ⟨247, 34, 6, 8, 82⟩,
  ⟨247, 36, 6, 6, 84⟩,
  ⟨247, 37, 6, 8, 102⟩,
  ⟨247, 48, 6, 6, 84⟩,
  ⟨247, 50, 6, 8, 102⟩,
  ⟨247, 52, 6, 8, 104⟩,
  ⟨247, 64, 6, 6, 52⟩,
  ⟨247, 65, 6, 8, 82⟩,
  ⟨247, 66, 6, 8, 82⟩,
  ⟨247, 68, 6, 6, 84⟩,
  ⟨247, 69, 6, 8, 102⟩,
  ⟨247, 80, 6, 6, 84⟩,
  ⟨247, 82, 6, 8, 102⟩,
  ⟨247, 84, 6, 8, 104⟩,
  ⟨247, 96, 6, 8, 82⟩,
  ⟨247, 97, 4, 8, 96⟩,
  ⟨247, 98, 4, 8, 96⟩,
  ⟨247, 100, 6, 8, 102⟩,
  ⟨247, 101, 4, 8, 102⟩,
  ⟨247, 112, 6, 8, 102⟩,
  ⟨247, 114, 4, 8, 102⟩,
  ⟨247, 116, 4, 8, 110⟩,
  ⟨247, 128, 6, 6, 52⟩,
  ⟨247, 129, 6, 8, 82⟩,
  ⟨247, 130, 6, 8, 82⟩,
  ⟨247, 132, 6, 6, 84⟩,
  ⟨247, 133, 6, 8, 102⟩,
  ⟨247, 144, 6, 6, 84⟩,
  ⟨247, 146, 6, 8, 102⟩,
  ⟨247, 148, 6, 8, 104⟩,
  ⟨247, 160, 6, 8, 82⟩,
  ⟨247, 161, 4, 8, 96⟩,
  ⟨247, 162, 4, 8, 96⟩,
  ⟨247, 164, 6, 8, 102⟩,
  ⟨247, 165, 4, 8, 102⟩,
  ⟨247, 176, 6, 8, 102⟩,
  ⟨247, 178, 4, 8, 102⟩,
  ⟨247, 180, 4, 8, 110⟩,
  ⟨247, 192, 6, 8, 82⟩,
  ⟨247, 193, 4, 8, 96⟩,
  ⟨247, 194, 4, 8, 96⟩,
  ⟨247, 196, 6, 8, 102⟩,
  ⟨247, 197, 4, 8, 102⟩,
  ⟨247, 208, 6, 8, 102⟩,
  ⟨247, 210, 4, 8, 102⟩,
  ⟨247, 212, 4, 8, 110⟩,
  ⟨247, 224, 4, 8, 96⟩,
  ⟨247, 225, 4, 8, 94⟩,
  ⟨247, 226, 4, 8, 94⟩,
  ⟨247, 228, 4, 8, 102⟩,
  ⟨247, 240, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L5Range247Keys : erdos1011PriceS10A4L5Range247Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range247Domain 247 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range247Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range247Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range247 {R J : Nat}
    (hR : 247 ≤ R ∧ R < 248) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range247Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range247Keys erdos1011PriceS10A4L5Range247Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range247
