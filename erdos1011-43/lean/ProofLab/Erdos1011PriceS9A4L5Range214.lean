import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range214Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 8, 6, 40⟩,
  ⟨214, 4, 8, 6, 40⟩,
  ⟨214, 16, 8, 4, 38⟩,
  ⟨214, 18, 8, 6, 64⟩,
  ⟨214, 20, 8, 6, 64⟩,
  ⟨214, 64, 8, 8, 40⟩,
  ⟨214, 66, 6, 8, 62⟩,
  ⟨214, 68, 6, 8, 62⟩,
  ⟨214, 80, 6, 8, 64⟩,
  ⟨214, 82, 6, 8, 70⟩,
  ⟨214, 84, 6, 8, 70⟩,
  ⟨214, 128, 8, 8, 40⟩,
  ⟨214, 130, 6, 8, 62⟩,
  ⟨214, 132, 6, 8, 62⟩,
  ⟨214, 144, 6, 8, 64⟩,
  ⟨214, 146, 6, 8, 70⟩,
  ⟨214, 148, 6, 8, 70⟩,
  ⟨214, 192, 6, 8, 56⟩,
  ⟨214, 194, 4, 8, 60⟩,
  ⟨214, 196, 4, 8, 60⟩,
  ⟨214, 208, 6, 8, 64⟩,
  ⟨214, 210, 4, 8, 58⟩,
  ⟨214, 212, 4, 8, 58⟩,
  ⟨215, 1, 6, 6, 44⟩,
  ⟨215, 2, 6, 6, 44⟩,
  ⟨215, 4, 6, 4, 44⟩,
  ⟨215, 5, 6, 6, 70⟩,
  ⟨215, 16, 6, 4, 44⟩,
  ⟨215, 18, 6, 6, 70⟩,
  ⟨215, 20, 6, 6, 70⟩,
  ⟨215, 64, 6, 6, 44⟩,
  ⟨215, 65, 6, 8, 68⟩,
  ⟨215, 66, 6, 8, 68⟩,
  ⟨215, 68, 6, 6, 70⟩,
  ⟨215, 69, 4, 8, 82⟩,
  ⟨215, 80, 6, 6, 70⟩,
  ⟨215, 82, 4, 8, 82⟩,
  ⟨215, 84, 6, 8, 84⟩,
  ⟨215, 128, 6, 6, 44⟩,
  ⟨215, 129, 6, 8, 68⟩,
  ⟨215, 130, 6, 8, 68⟩,
  ⟨215, 132, 6, 6, 70⟩,
  ⟨215, 133, 4, 8, 82⟩,
  ⟨215, 144, 6, 6, 70⟩,
  ⟨215, 146, 4, 8, 82⟩,
  ⟨215, 148, 6, 8, 84⟩,
  ⟨215, 192, 6, 8, 68⟩,
  ⟨215, 193, 4, 8, 74⟩,
  ⟨215, 194, 4, 8, 74⟩,
  ⟨215, 196, 4, 8, 82⟩,
  ⟨215, 197, 4, 8, 76⟩,
  ⟨215, 208, 4, 8, 82⟩,
  ⟨215, 210, 4, 8, 76⟩,
  ⟨215, 212, 4, 8, 84⟩,
  ⟨216, 8, 8, 8, 32⟩,
  ⟨216, 16, 8, 8, 32⟩,
  ⟨216, 64, 8, 8, 32⟩,
  ⟨216, 72, 8, 8, 48⟩,
  ⟨216, 80, 8, 8, 48⟩,
  ⟨216, 128, 8, 8, 32⟩,
  ⟨216, 136, 8, 8, 48⟩,
  ⟨216, 144, 8, 8, 48⟩,
  ⟨216, 192, 6, 8, 48⟩,
  ⟨216, 200, 6, 8, 46⟩,
  ⟨216, 208, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L5Range214Keys : erdos1011PriceS9A4L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range214Domain 214 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range214Keys erdos1011PriceS9A4L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range214
