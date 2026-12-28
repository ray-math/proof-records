import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range250Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 6, 2, 40⟩,
  ⟨250, 8, 6, 4, 42⟩,
  ⟨250, 10, 6, 4, 66⟩,
  ⟨250, 16, 6, 4, 42⟩,
  ⟨250, 18, 6, 4, 66⟩,
  ⟨250, 32, 6, 6, 42⟩,
  ⟨250, 34, 6, 6, 66⟩,
  ⟨250, 40, 6, 6, 68⟩,
  ⟨250, 42, 4, 6, 82⟩,
  ⟨250, 48, 6, 6, 68⟩,
  ⟨250, 50, 4, 6, 82⟩,
  ⟨250, 64, 6, 6, 42⟩,
  ⟨250, 66, 6, 6, 66⟩,
  ⟨250, 72, 6, 6, 68⟩,
  ⟨250, 74, 4, 6, 82⟩,
  ⟨250, 80, 6, 6, 68⟩,
  ⟨250, 82, 4, 6, 82⟩,
  ⟨250, 96, 4, 8, 62⟩,
  ⟨250, 98, 4, 8, 74⟩,
  ⟨250, 104, 4, 8, 72⟩,
  ⟨250, 106, 4, 8, 76⟩,
  ⟨250, 112, 4, 8, 72⟩,
  ⟨250, 114, 4, 8, 76⟩,
  ⟨250, 128, 6, 6, 42⟩,
  ⟨250, 130, 6, 6, 66⟩,
  ⟨250, 136, 6, 6, 68⟩,
  ⟨250, 138, 4, 6, 82⟩,
  ⟨250, 144, 6, 6, 68⟩,
  ⟨250, 146, 4, 6, 82⟩,
  ⟨250, 160, 4, 8, 62⟩,
  ⟨250, 162, 4, 8, 74⟩,
  ⟨250, 168, 4, 8, 72⟩,
  ⟨250, 170, 4, 8, 76⟩,
  ⟨250, 176, 4, 8, 72⟩,
  ⟨250, 178, 4, 8, 76⟩,
  ⟨250, 192, 4, 8, 62⟩,
  ⟨250, 194, 4, 8, 74⟩,
  ⟨250, 200, 4, 8, 72⟩,
  ⟨250, 202, 4, 8, 76⟩,
  ⟨250, 208, 4, 8, 72⟩,
  ⟨250, 210, 4, 8, 76⟩,
  ⟨250, 224, 3, 8, 62⟩,
  ⟨250, 226, 0, 8, 64⟩,
  ⟨250, 232, 2, 8, 60⟩,
  ⟨250, 240, 2, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range250Keys : erdos1011PriceS9A4L5Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range250Domain 250 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range250Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range250Keys erdos1011PriceS9A4L5Range250Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range250
