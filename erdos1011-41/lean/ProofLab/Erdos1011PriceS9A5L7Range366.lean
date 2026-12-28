import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range366Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range366Table : List Erdos1011PriceWitness := [
  ⟨366, 2, 6, 4, 40⟩,
  ⟨366, 4, 6, 6, 40⟩,
  ⟨366, 8, 6, 4, 40⟩,
  ⟨366, 10, 6, 6, 64⟩,
  ⟨366, 32, 6, 4, 40⟩,
  ⟨366, 34, 6, 6, 64⟩,
  ⟨366, 36, 4, 6, 64⟩,
  ⟨366, 40, 6, 6, 66⟩,
  ⟨366, 42, 5, 6, 80⟩,
  ⟨366, 64, 6, 4, 40⟩,
  ⟨366, 66, 6, 6, 66⟩,
  ⟨366, 68, 4, 6, 64⟩,
  ⟨366, 72, 6, 6, 64⟩,
  ⟨366, 74, 5, 6, 80⟩,
  ⟨366, 256, 6, 6, 40⟩,
  ⟨366, 258, 4, 6, 64⟩,
  ⟨366, 260, 4, 8, 58⟩,
  ⟨366, 264, 4, 6, 64⟩,
  ⟨366, 266, 4, 8, 74⟩,
  ⟨366, 288, 4, 6, 64⟩,
  ⟨366, 290, 4, 8, 74⟩,
  ⟨366, 292, 4, 8, 70⟩,
  ⟨366, 296, 4, 8, 76⟩,
  ⟨366, 298, 4, 8, 80⟩,
  ⟨366, 320, 4, 6, 64⟩,
  ⟨366, 322, 4, 8, 76⟩,
  ⟨366, 324, 4, 8, 70⟩,
  ⟨366, 328, 4, 8, 74⟩,
  ⟨366, 330, 4, 8, 80⟩,
  ⟨367, 1, 4, 4, 38⟩,
  ⟨367, 2, 4, 4, 38⟩,
  ⟨367, 4, 4, 4, 38⟩,
  ⟨367, 5, 4, 6, 60⟩,
  ⟨367, 8, 4, 2, 38⟩,
  ⟨367, 9, 4, 4, 60⟩,
  ⟨367, 10, 4, 4, 60⟩,
  ⟨367, 32, 4, 2, 38⟩,
  ⟨367, 33, 4, 4, 60⟩,
  ⟨367, 34, 4, 4, 60⟩,
  ⟨367, 36, 4, 4, 60⟩,
  ⟨367, 37, 4, 6, 76⟩,
  ⟨367, 40, 4, 4, 60⟩,
  ⟨367, 41, 4, 6, 76⟩,
  ⟨367, 42, 4, 6, 76⟩,
  ⟨367, 64, 4, 4, 38⟩,
  ⟨367, 66, 4, 6, 60⟩,
  ⟨367, 68, 4, 6, 60⟩,
  ⟨367, 72, 4, 4, 60⟩,
  ⟨367, 74, 4, 6, 76⟩,
  ⟨367, 256, 4, 4, 38⟩,
  ⟨367, 257, 4, 6, 60⟩,
  ⟨367, 258, 4, 6, 60⟩,
  ⟨367, 260, 4, 6, 60⟩,
  ⟨367, 261, 3, 8, 76⟩,
  ⟨367, 264, 4, 4, 60⟩,
  ⟨367, 265, 4, 6, 76⟩,
  ⟨367, 266, 4, 6, 76⟩,
  ⟨367, 288, 4, 4, 60⟩,
  ⟨367, 289, 4, 6, 76⟩,
  ⟨367, 290, 4, 6, 76⟩,
  ⟨367, 292, 4, 6, 76⟩,
  ⟨367, 293, 3, 8, 85⟩,
  ⟨367, 296, 4, 6, 76⟩,
  ⟨367, 297, 4, 8, 88⟩,
  ⟨367, 298, 4, 8, 88⟩,
  ⟨367, 320, 4, 6, 60⟩,
  ⟨367, 322, 3, 8, 76⟩,
  ⟨367, 324, 3, 8, 74⟩,
  ⟨367, 328, 4, 6, 76⟩,
  ⟨367, 330, 3, 8, 85⟩,
  ⟨368, 16, 8, 6, 32⟩,
  ⟨368, 32, 8, 8, 32⟩,
  ⟨368, 64, 8, 6, 32⟩,
  ⟨368, 80, 8, 8, 48⟩,
  ⟨368, 256, 8, 8, 32⟩,
  ⟨368, 272, 6, 8, 50⟩,
  ⟨368, 288, 6, 10, 48⟩,
  ⟨368, 320, 6, 8, 50⟩,
  ⟨368, 336, 6, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range366Keys : erdos1011PriceS9A5L7Range366Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range366Domain 366 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range366Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range366Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range366 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 369) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range366Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range366Keys erdos1011PriceS9A5L7Range366Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range366
