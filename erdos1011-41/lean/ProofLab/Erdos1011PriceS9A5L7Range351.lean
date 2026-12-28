import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range351Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 4, 4, 38⟩,
  ⟨351, 2, 4, 4, 38⟩,
  ⟨351, 4, 4, 4, 38⟩,
  ⟨351, 5, 4, 6, 60⟩,
  ⟨351, 8, 4, 4, 38⟩,
  ⟨351, 9, 4, 6, 60⟩,
  ⟨351, 10, 4, 6, 60⟩,
  ⟨351, 16, 4, 2, 38⟩,
  ⟨351, 17, 4, 4, 60⟩,
  ⟨351, 18, 4, 4, 60⟩,
  ⟨351, 20, 4, 4, 60⟩,
  ⟨351, 21, 4, 6, 76⟩,
  ⟨351, 64, 4, 2, 38⟩,
  ⟨351, 66, 4, 4, 60⟩,
  ⟨351, 68, 4, 4, 60⟩,
  ⟨351, 72, 4, 4, 60⟩,
  ⟨351, 74, 4, 6, 76⟩,
  ⟨351, 80, 4, 4, 60⟩,
  ⟨351, 82, 4, 6, 76⟩,
  ⟨351, 84, 4, 6, 76⟩,
  ⟨351, 256, 4, 4, 38⟩,
  ⟨351, 257, 4, 6, 60⟩,
  ⟨351, 258, 4, 6, 60⟩,
  ⟨351, 260, 4, 6, 60⟩,
  ⟨351, 261, 3, 8, 76⟩,
  ⟨351, 264, 4, 6, 60⟩,
  ⟨351, 265, 3, 8, 74⟩,
  ⟨351, 266, 3, 8, 76⟩,
  ⟨351, 272, 4, 4, 60⟩,
  ⟨351, 273, 4, 6, 76⟩,
  ⟨351, 274, 4, 6, 76⟩,
  ⟨351, 276, 4, 6, 76⟩,
  ⟨351, 277, 3, 8, 85⟩,
  ⟨351, 320, 4, 4, 60⟩,
  ⟨351, 322, 4, 6, 76⟩,
  ⟨351, 324, 4, 6, 76⟩,
  ⟨351, 328, 4, 6, 76⟩,
  ⟨351, 330, 3, 8, 85⟩,
  ⟨351, 336, 4, 6, 76⟩,
  ⟨351, 338, 4, 8, 88⟩,
  ⟨351, 340, 4, 8, 88⟩,
  ⟨352, 32, 8, 8, 26⟩,
  ⟨352, 64, 8, 8, 26⟩,
  ⟨352, 256, 8, 8, 26⟩,
  ⟨352, 288, 8, 10, 36⟩,
  ⟨352, 320, 8, 10, 36⟩,
  ⟨353, 1, 8, 6, 32⟩,
  ⟨353, 32, 8, 6, 32⟩,
  ⟨353, 33, 8, 8, 48⟩,
  ⟨353, 64, 8, 8, 32⟩,
  ⟨353, 256, 8, 8, 32⟩,
  ⟨353, 257, 6, 8, 50⟩,
  ⟨353, 288, 6, 8, 50⟩,
  ⟨353, 289, 6, 10, 54⟩,
  ⟨353, 320, 6, 10, 48⟩,
  ⟨354, 2, 8, 6, 32⟩,
  ⟨354, 32, 8, 8, 34⟩,
  ⟨354, 34, 8, 8, 50⟩,
  ⟨354, 64, 8, 6, 34⟩,
  ⟨354, 66, 8, 8, 50⟩,
  ⟨354, 256, 6, 8, 34⟩,
  ⟨354, 258, 6, 8, 48⟩,
  ⟨354, 288, 6, 10, 46⟩,
  ⟨354, 290, 6, 10, 50⟩,
  ⟨354, 320, 6, 8, 48⟩,
  ⟨354, 322, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L7Range351Keys : erdos1011PriceS9A5L7Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range351Domain 351 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range351Keys erdos1011PriceS9A5L7Range351Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range351
