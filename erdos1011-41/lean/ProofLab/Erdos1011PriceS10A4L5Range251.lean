import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range251Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 6, 6, 52⟩,
  ⟨251, 2, 6, 4, 52⟩,
  ⟨251, 8, 6, 4, 52⟩,
  ⟨251, 9, 6, 6, 84⟩,
  ⟨251, 10, 6, 6, 84⟩,
  ⟨251, 16, 6, 6, 52⟩,
  ⟨251, 18, 6, 6, 84⟩,
  ⟨251, 32, 6, 6, 52⟩,
  ⟨251, 33, 6, 8, 82⟩,
  ⟨251, 34, 6, 6, 84⟩,
  ⟨251, 40, 6, 6, 84⟩,
  ⟨251, 41, 6, 8, 102⟩,
  ⟨251, 42, 6, 8, 104⟩,
  ⟨251, 48, 6, 8, 82⟩,
  ⟨251, 50, 6, 8, 102⟩,
  ⟨251, 64, 6, 6, 52⟩,
  ⟨251, 65, 6, 8, 82⟩,
  ⟨251, 66, 6, 6, 84⟩,
  ⟨251, 72, 6, 6, 84⟩,
  ⟨251, 73, 6, 8, 102⟩,
  ⟨251, 74, 6, 8, 104⟩,
  ⟨251, 80, 6, 8, 82⟩,
  ⟨251, 82, 6, 8, 102⟩,
  ⟨251, 96, 6, 8, 82⟩,
  ⟨251, 97, 4, 8, 96⟩,
  ⟨251, 98, 6, 8, 102⟩,
  ⟨251, 104, 6, 8, 102⟩,
  ⟨251, 105, 4, 8, 102⟩,
  ⟨251, 106, 4, 8, 110⟩,
  ⟨251, 112, 4, 8, 96⟩,
  ⟨251, 114, 4, 8, 102⟩,
  ⟨251, 128, 6, 6, 52⟩,
  ⟨251, 129, 6, 8, 82⟩,
  ⟨251, 130, 6, 6, 84⟩,
  ⟨251, 136, 6, 6, 84⟩,
  ⟨251, 137, 6, 8, 102⟩,
  ⟨251, 138, 6, 8, 104⟩,
  ⟨251, 144, 6, 8, 82⟩,
  ⟨251, 146, 6, 8, 102⟩,
  ⟨251, 160, 6, 8, 82⟩,
  ⟨251, 161, 4, 8, 96⟩,
  ⟨251, 162, 6, 8, 102⟩,
  ⟨251, 168, 6, 8, 102⟩,
  ⟨251, 169, 4, 8, 102⟩,
  ⟨251, 170, 4, 8, 110⟩,
  ⟨251, 176, 4, 8, 96⟩,
  ⟨251, 178, 4, 8, 102⟩,
  ⟨251, 192, 6, 8, 82⟩,
  ⟨251, 193, 4, 8, 96⟩,
  ⟨251, 194, 6, 8, 102⟩,
  ⟨251, 200, 6, 8, 102⟩,
  ⟨251, 201, 4, 8, 102⟩,
  ⟨251, 202, 4, 8, 110⟩,
  ⟨251, 208, 4, 8, 96⟩,
  ⟨251, 210, 4, 8, 102⟩,
  ⟨251, 224, 4, 8, 96⟩,
  ⟨251, 225, 4, 8, 94⟩,
  ⟨251, 226, 4, 8, 102⟩,
  ⟨251, 232, 4, 8, 102⟩,
  ⟨251, 240, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range251Keys : erdos1011PriceS10A4L5Range251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range251Domain 251 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range251Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range251Keys erdos1011PriceS10A4L5Range251Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range251
