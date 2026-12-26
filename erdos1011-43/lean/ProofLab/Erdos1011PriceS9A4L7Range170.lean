import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range170Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range170Table : List Erdos1011PriceWitness := [
  ⟨170, 2, 8, 6, 32⟩,
  ⟨170, 8, 8, 6, 30⟩,
  ⟨170, 10, 8, 6, 48⟩,
  ⟨170, 32, 8, 6, 32⟩,
  ⟨170, 34, 8, 6, 48⟩,
  ⟨170, 40, 8, 6, 48⟩,
  ⟨170, 42, 8, 8, 48⟩,
  ⟨170, 128, 6, 8, 30⟩,
  ⟨170, 130, 6, 8, 42⟩,
  ⟨170, 136, 6, 8, 44⟩,
  ⟨170, 138, 6, 8, 44⟩,
  ⟨170, 160, 6, 8, 42⟩,
  ⟨170, 162, 4, 8, 40⟩,
  ⟨170, 168, 6, 8, 44⟩,
  ⟨170, 170, 0, 8, 32⟩,
  ⟨171, 1, 8, 6, 40⟩,
  ⟨171, 2, 8, 6, 40⟩,
  ⟨171, 8, 8, 4, 38⟩,
  ⟨171, 9, 6, 6, 60⟩,
  ⟨171, 10, 6, 6, 62⟩,
  ⟨171, 32, 8, 4, 38⟩,
  ⟨171, 33, 6, 6, 62⟩,
  ⟨171, 34, 6, 6, 60⟩,
  ⟨171, 40, 6, 6, 60⟩,
  ⟨171, 41, 6, 6, 70⟩,
  ⟨171, 42, 6, 6, 70⟩,
  ⟨171, 128, 6, 8, 36⟩,
  ⟨171, 129, 4, 8, 54⟩,
  ⟨171, 130, 4, 8, 54⟩,
  ⟨171, 136, 6, 8, 56⟩,
  ⟨171, 137, 4, 8, 60⟩,
  ⟨171, 138, 4, 8, 60⟩,
  ⟨171, 160, 6, 8, 56⟩,
  ⟨171, 161, 4, 8, 60⟩,
  ⟨171, 162, 4, 8, 60⟩,
  ⟨171, 168, 6, 8, 64⟩,
  ⟨171, 169, 4, 8, 58⟩,
  ⟨171, 170, 4, 8, 58⟩,
  ⟨172, 4, 8, 8, 32⟩,
  ⟨172, 8, 8, 6, 32⟩,
  ⟨172, 32, 8, 6, 30⟩,
  ⟨172, 36, 8, 8, 48⟩,
  ⟨172, 40, 8, 8, 48⟩,
  ⟨172, 128, 6, 8, 32⟩,
  ⟨172, 132, 6, 8, 42⟩,
  ⟨172, 136, 6, 8, 44⟩,
  ⟨172, 160, 6, 8, 46⟩,
  ⟨172, 164, 6, 8, 44⟩,
  ⟨172, 168, 6, 8, 46⟩,
  ⟨173, 1, 8, 4, 38⟩,
  ⟨173, 4, 8, 6, 40⟩,
  ⟨173, 5, 6, 6, 62⟩,
  ⟨173, 8, 8, 6, 40⟩,
  ⟨173, 9, 6, 6, 60⟩,
  ⟨173, 32, 8, 4, 38⟩,
  ⟨173, 33, 6, 6, 60⟩,
  ⟨173, 36, 6, 6, 60⟩,
  ⟨173, 37, 6, 6, 70⟩,
  ⟨173, 40, 6, 6, 62⟩,
  ⟨173, 41, 6, 6, 70⟩,
  ⟨173, 128, 6, 8, 36⟩,
  ⟨173, 129, 6, 8, 56⟩,
  ⟨173, 132, 4, 8, 54⟩,
  ⟨173, 133, 4, 8, 60⟩,
  ⟨173, 136, 4, 8, 54⟩,
  ⟨173, 137, 4, 8, 60⟩,
  ⟨173, 160, 6, 8, 56⟩,
  ⟨173, 161, 6, 8, 64⟩,
  ⟨173, 164, 4, 8, 60⟩,
  ⟨173, 165, 4, 8, 58⟩,
  ⟨173, 168, 4, 8, 60⟩,
  ⟨173, 169, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L7Range170Keys : erdos1011PriceS9A4L7Range170Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range170Domain 170 4 := by decide +kernel

theorem erdos1011PriceS9A4L7Range170Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range170Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range170 {R J : Nat}
    (hR : 170 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range170Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range170Keys erdos1011PriceS9A4L7Range170Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range170
