import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range785Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range785Table : List Erdos1011PriceWitness := [
  ⟨785, 1, 8, 8, 32⟩,
  ⟨785, 16, 8, 8, 32⟩,
  ⟨785, 17, 8, 8, 48⟩,
  ⟨785, 256, 8, 8, 32⟩,
  ⟨785, 257, 8, 8, 48⟩,
  ⟨785, 272, 8, 8, 48⟩,
  ⟨785, 273, 8, 8, 48⟩,
  ⟨785, 512, 8, 8, 32⟩,
  ⟨785, 513, 8, 8, 48⟩,
  ⟨785, 528, 8, 8, 48⟩,
  ⟨785, 529, 8, 8, 48⟩,
  ⟨785, 768, 6, 8, 48⟩,
  ⟨785, 769, 6, 8, 46⟩,
  ⟨785, 784, 6, 8, 46⟩,
  ⟨785, 785, 0, 8, 32⟩,
  ⟨786, 2, 8, 8, 32⟩,
  ⟨786, 16, 8, 8, 32⟩,
  ⟨786, 18, 8, 8, 48⟩,
  ⟨786, 256, 8, 8, 32⟩,
  ⟨786, 258, 8, 8, 48⟩,
  ⟨786, 272, 8, 8, 48⟩,
  ⟨786, 274, 8, 8, 48⟩,
  ⟨786, 512, 8, 8, 32⟩,
  ⟨786, 514, 8, 8, 48⟩,
  ⟨786, 528, 8, 8, 48⟩,
  ⟨786, 530, 8, 8, 48⟩,
  ⟨786, 768, 6, 8, 48⟩,
  ⟨786, 770, 6, 8, 46⟩,
  ⟨786, 784, 6, 8, 46⟩,
  ⟨786, 786, 0, 8, 32⟩,
  ⟨787, 1, 8, 8, 40⟩,
  ⟨787, 2, 8, 8, 40⟩,
  ⟨787, 16, 8, 6, 40⟩,
  ⟨787, 17, 8, 8, 64⟩,
  ⟨787, 18, 8, 8, 64⟩,
  ⟨787, 256, 8, 8, 40⟩,
  ⟨787, 257, 8, 8, 64⟩,
  ⟨787, 258, 8, 8, 64⟩,
  ⟨787, 272, 8, 8, 64⟩,
  ⟨787, 273, 6, 8, 72⟩,
  ⟨787, 274, 6, 8, 72⟩,
  ⟨787, 512, 8, 8, 40⟩,
  ⟨787, 513, 8, 8, 64⟩,
  ⟨787, 514, 8, 8, 64⟩,
  ⟨787, 528, 8, 8, 64⟩,
  ⟨787, 529, 6, 8, 72⟩,
  ⟨787, 530, 6, 8, 72⟩,
  ⟨787, 768, 6, 8, 62⟩,
  ⟨787, 769, 6, 8, 66⟩,
  ⟨787, 770, 6, 8, 66⟩,
  ⟨787, 784, 6, 8, 68⟩,
  ⟨787, 785, 6, 8, 60⟩,
  ⟨787, 786, 6, 8, 60⟩,
  ⟨788, 4, 8, 6, 32⟩,
  ⟨788, 16, 8, 6, 32⟩,
  ⟨788, 20, 8, 8, 48⟩,
  ⟨788, 256, 8, 8, 32⟩,
  ⟨788, 260, 8, 8, 48⟩,
  ⟨788, 272, 8, 8, 48⟩,
  ⟨788, 276, 8, 8, 48⟩,
  ⟨788, 512, 8, 8, 32⟩,
  ⟨788, 516, 8, 8, 48⟩,
  ⟨788, 528, 8, 8, 48⟩,
  ⟨788, 532, 8, 8, 48⟩,
  ⟨788, 768, 6, 8, 44⟩,
  ⟨788, 772, 6, 8, 44⟩,
  ⟨788, 784, 6, 8, 44⟩,
  ⟨788, 788, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range785Keys : erdos1011PriceS10A4L7Range785Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range785Domain 785 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range785Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range785Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range785 {R J : Nat}
    (hR : 785 ≤ R ∧ R < 789) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range785Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range785Keys erdos1011PriceS10A4L7Range785Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range785
