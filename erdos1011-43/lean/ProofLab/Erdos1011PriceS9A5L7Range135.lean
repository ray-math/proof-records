import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range135Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range135Table : List Erdos1011PriceWitness := [
  ⟨135, 1, 8, 6, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 6, 32⟩,
  ⟨135, 5, 8, 8, 48⟩,
  ⟨135, 128, 8, 8, 32⟩,
  ⟨135, 129, 6, 8, 50⟩,
  ⟨135, 130, 6, 10, 48⟩,
  ⟨135, 132, 6, 8, 50⟩,
  ⟨135, 133, 6, 10, 54⟩,
  ⟨136, 8, 10, 8, 18⟩,
  ⟨136, 128, 8, 10, 18⟩,
  ⟨136, 136, 0, 10, 20⟩,
  ⟨137, 1, 8, 8, 28⟩,
  ⟨137, 8, 8, 8, 28⟩,
  ⟨137, 9, 8, 8, 36⟩,
  ⟨137, 128, 8, 10, 26⟩,
  ⟨137, 129, 6, 10, 36⟩,
  ⟨137, 136, 6, 10, 36⟩,
  ⟨137, 137, 0, 10, 30⟩,
  ⟨138, 2, 10, 6, 28⟩,
  ⟨138, 8, 10, 6, 28⟩,
  ⟨138, 10, 10, 8, 36⟩,
  ⟨138, 128, 6, 10, 26⟩,
  ⟨138, 130, 6, 10, 34⟩,
  ⟨138, 136, 6, 10, 34⟩,
  ⟨138, 138, 0, 10, 30⟩,
  ⟨139, 1, 8, 8, 34⟩,
  ⟨139, 2, 8, 6, 34⟩,
  ⟨139, 8, 8, 6, 32⟩,
  ⟨139, 9, 8, 8, 50⟩,
  ⟨139, 10, 8, 8, 50⟩,
  ⟨139, 128, 6, 8, 34⟩,
  ⟨139, 129, 6, 10, 46⟩,
  ⟨139, 130, 6, 8, 48⟩,
  ⟨139, 136, 6, 8, 48⟩,
  ⟨139, 137, 6, 10, 50⟩,
  ⟨139, 138, 6, 10, 52⟩,
  ⟨140, 4, 8, 8, 26⟩,
  ⟨140, 8, 8, 8, 26⟩,
  ⟨140, 128, 8, 8, 26⟩,
  ⟨140, 132, 8, 10, 36⟩,
  ⟨140, 136, 8, 10, 36⟩,
  ⟨141, 1, 8, 6, 32⟩,
  ⟨141, 4, 8, 6, 34⟩,
  ⟨141, 5, 8, 8, 50⟩,
  ⟨141, 8, 8, 8, 34⟩,
  ⟨141, 9, 8, 8, 50⟩,
  ⟨141, 128, 6, 8, 34⟩,
  ⟨141, 129, 6, 8, 48⟩,
  ⟨141, 132, 6, 8, 48⟩,
  ⟨141, 133, 6, 10, 52⟩,
  ⟨141, 136, 6, 10, 46⟩,
  ⟨141, 137, 6, 10, 50⟩,
  ⟨142, 2, 8, 6, 32⟩,
  ⟨142, 4, 8, 8, 32⟩,
  ⟨142, 8, 8, 6, 32⟩,
  ⟨142, 10, 8, 8, 48⟩,
  ⟨142, 128, 8, 8, 32⟩,
  ⟨142, 130, 6, 8, 50⟩,
  ⟨142, 132, 6, 10, 48⟩,
  ⟨142, 136, 6, 8, 50⟩,
  ⟨142, 138, 6, 10, 54⟩,
  ⟨143, 1, 6, 6, 36⟩,
  ⟨143, 2, 6, 6, 36⟩,
  ⟨143, 4, 6, 6, 36⟩,
  ⟨143, 5, 6, 8, 56⟩,
  ⟨143, 8, 6, 6, 36⟩,
  ⟨143, 9, 6, 6, 56⟩,
  ⟨143, 10, 6, 8, 56⟩,
  ⟨143, 128, 6, 6, 36⟩,
  ⟨143, 129, 6, 8, 56⟩,
  ⟨143, 130, 6, 8, 56⟩,
  ⟨143, 132, 6, 8, 56⟩,
  ⟨143, 133, 6, 8, 68⟩,
  ⟨143, 136, 6, 8, 56⟩,
  ⟨143, 137, 6, 8, 66⟩,
  ⟨143, 138, 6, 8, 68⟩,
  ⟨144, 16, 10, 8, 18⟩,
  ⟨144, 128, 8, 10, 18⟩,
  ⟨144, 144, 0, 10, 20⟩]

theorem erdos1011PriceS9A5L7Range135Keys : erdos1011PriceS9A5L7Range135Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range135Domain 135 10 := by decide +kernel

theorem erdos1011PriceS9A5L7Range135Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range135Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range135 {R J : Nat}
    (hR : 135 ≤ R ∧ R < 145) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range135Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range135Keys erdos1011PriceS9A5L7Range135Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range135
