import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range165Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range165Table : List Erdos1011PriceWitness := [
  ⟨165, 1, 8, 6, 30⟩,
  ⟨165, 4, 8, 6, 32⟩,
  ⟨165, 5, 8, 6, 48⟩,
  ⟨165, 32, 8, 6, 32⟩,
  ⟨165, 33, 8, 6, 48⟩,
  ⟨165, 36, 8, 6, 48⟩,
  ⟨165, 37, 8, 8, 48⟩,
  ⟨165, 128, 6, 8, 30⟩,
  ⟨165, 129, 6, 8, 44⟩,
  ⟨165, 132, 6, 8, 42⟩,
  ⟨165, 133, 6, 8, 44⟩,
  ⟨165, 160, 6, 8, 42⟩,
  ⟨165, 161, 6, 8, 44⟩,
  ⟨165, 164, 4, 8, 40⟩,
  ⟨165, 165, 0, 8, 32⟩,
  ⟨166, 2, 8, 8, 32⟩,
  ⟨166, 4, 8, 8, 32⟩,
  ⟨166, 32, 8, 6, 32⟩,
  ⟨166, 34, 8, 8, 48⟩,
  ⟨166, 36, 8, 8, 48⟩,
  ⟨166, 128, 8, 8, 32⟩,
  ⟨166, 130, 6, 8, 46⟩,
  ⟨166, 132, 6, 8, 46⟩,
  ⟨166, 160, 6, 8, 48⟩,
  ⟨166, 162, 6, 8, 46⟩,
  ⟨166, 164, 6, 8, 46⟩,
  ⟨167, 1, 8, 6, 38⟩,
  ⟨167, 2, 6, 8, 38⟩,
  ⟨167, 4, 6, 6, 40⟩,
  ⟨167, 5, 6, 6, 60⟩,
  ⟨167, 32, 8, 4, 38⟩,
  ⟨167, 33, 6, 6, 60⟩,
  ⟨167, 34, 6, 8, 58⟩,
  ⟨167, 36, 6, 6, 58⟩,
  ⟨167, 37, 6, 8, 68⟩,
  ⟨167, 128, 6, 8, 38⟩,
  ⟨167, 129, 6, 8, 58⟩,
  ⟨167, 130, 6, 8, 54⟩,
  ⟨167, 132, 6, 8, 56⟩,
  ⟨167, 133, 6, 8, 64⟩,
  ⟨167, 160, 6, 8, 58⟩,
  ⟨167, 161, 6, 8, 66⟩,
  ⟨167, 162, 4, 8, 62⟩,
  ⟨167, 164, 6, 8, 64⟩,
  ⟨167, 165, 6, 8, 60⟩,
  ⟨168, 8, 8, 6, 24⟩,
  ⟨168, 32, 8, 6, 24⟩,
  ⟨168, 40, 8, 8, 32⟩,
  ⟨168, 128, 6, 8, 24⟩,
  ⟨168, 136, 6, 8, 30⟩,
  ⟨168, 160, 6, 8, 30⟩,
  ⟨168, 168, 0, 8, 24⟩,
  ⟨169, 1, 8, 6, 32⟩,
  ⟨169, 8, 8, 6, 32⟩,
  ⟨169, 9, 8, 6, 48⟩,
  ⟨169, 32, 8, 6, 30⟩,
  ⟨169, 33, 8, 6, 48⟩,
  ⟨169, 40, 8, 6, 48⟩,
  ⟨169, 41, 8, 8, 48⟩,
  ⟨169, 128, 6, 8, 30⟩,
  ⟨169, 129, 6, 8, 42⟩,
  ⟨169, 136, 6, 8, 42⟩,
  ⟨169, 137, 4, 8, 40⟩,
  ⟨169, 160, 6, 8, 44⟩,
  ⟨169, 161, 6, 8, 44⟩,
  ⟨169, 168, 6, 8, 44⟩,
  ⟨169, 169, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L7Range165Keys : erdos1011PriceS9A4L7Range165Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range165Domain 165 5 := by decide +kernel

theorem erdos1011PriceS9A4L7Range165Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range165Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range165 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 170) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range165Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range165Keys erdos1011PriceS9A4L7Range165Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range165
