import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange351Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 4, 4, 42⟩,
  ⟨351, 2, 4, 4, 42⟩,
  ⟨351, 4, 4, 4, 42⟩,
  ⟨351, 5, 4, 6, 64⟩,
  ⟨351, 8, 4, 4, 42⟩,
  ⟨351, 9, 4, 6, 64⟩,
  ⟨351, 10, 4, 6, 64⟩,
  ⟨351, 16, 4, 4, 42⟩,
  ⟨351, 18, 4, 6, 64⟩,
  ⟨351, 20, 4, 6, 64⟩,
  ⟨351, 64, 4, 4, 42⟩,
  ⟨351, 65, 4, 6, 64⟩,
  ⟨351, 66, 4, 6, 64⟩,
  ⟨351, 68, 4, 6, 64⟩,
  ⟨351, 69, 4, 8, 82⟩,
  ⟨351, 72, 4, 6, 64⟩,
  ⟨351, 73, 4, 8, 82⟩,
  ⟨351, 74, 4, 8, 82⟩,
  ⟨351, 80, 4, 6, 64⟩,
  ⟨351, 82, 4, 8, 82⟩,
  ⟨351, 84, 4, 8, 82⟩,
  ⟨351, 256, 4, 4, 42⟩,
  ⟨351, 257, 4, 6, 64⟩,
  ⟨351, 258, 4, 6, 64⟩,
  ⟨351, 260, 4, 6, 64⟩,
  ⟨351, 261, 4, 8, 82⟩,
  ⟨351, 264, 4, 6, 64⟩,
  ⟨351, 265, 4, 8, 82⟩,
  ⟨351, 266, 4, 8, 82⟩,
  ⟨351, 272, 4, 6, 64⟩,
  ⟨351, 274, 4, 8, 82⟩,
  ⟨351, 276, 4, 8, 82⟩,
  ⟨351, 320, 4, 6, 64⟩,
  ⟨351, 321, 4, 8, 82⟩,
  ⟨351, 322, 4, 8, 82⟩,
  ⟨351, 324, 4, 8, 82⟩,
  ⟨351, 325, 4, 10, 96⟩,
  ⟨351, 328, 4, 8, 82⟩,
  ⟨351, 329, 4, 10, 96⟩,
  ⟨351, 330, 4, 10, 96⟩,
  ⟨351, 336, 4, 8, 82⟩,
  ⟨351, 338, 4, 10, 96⟩,
  ⟨351, 340, 4, 10, 96⟩,
  ⟨352, 32, 8, 8, 24⟩,
  ⟨352, 64, 8, 8, 24⟩,
  ⟨352, 96, 8, 10, 36⟩,
  ⟨352, 256, 8, 8, 24⟩,
  ⟨352, 288, 8, 10, 36⟩,
  ⟨352, 320, 8, 10, 36⟩,
  ⟨352, 352, 0, 12, 36⟩,
  ⟨353, 1, 8, 6, 30⟩,
  ⟨353, 32, 8, 8, 32⟩,
  ⟨353, 33, 8, 8, 48⟩,
  ⟨353, 64, 8, 8, 32⟩,
  ⟨353, 65, 8, 8, 48⟩,
  ⟨353, 96, 6, 10, 50⟩,
  ⟨353, 97, 6, 10, 54⟩,
  ⟨353, 256, 8, 8, 32⟩,
  ⟨353, 257, 8, 8, 48⟩,
  ⟨353, 288, 6, 10, 50⟩,
  ⟨353, 289, 6, 10, 54⟩,
  ⟨353, 320, 6, 10, 50⟩,
  ⟨353, 321, 6, 10, 54⟩,
  ⟨353, 352, 4, 10, 52⟩,
  ⟨353, 353, 0, 12, 48⟩,
  ⟨354, 2, 8, 6, 30⟩,
  ⟨354, 32, 8, 8, 32⟩,
  ⟨354, 34, 8, 8, 48⟩,
  ⟨354, 64, 8, 8, 32⟩,
  ⟨354, 66, 8, 8, 48⟩,
  ⟨354, 96, 6, 10, 50⟩,
  ⟨354, 98, 6, 10, 54⟩,
  ⟨354, 256, 8, 8, 32⟩,
  ⟨354, 258, 8, 8, 48⟩,
  ⟨354, 288, 6, 10, 50⟩,
  ⟨354, 290, 6, 10, 54⟩,
  ⟨354, 320, 6, 10, 50⟩,
  ⟨354, 322, 6, 10, 54⟩,
  ⟨354, 352, 4, 10, 52⟩,
  ⟨354, 354, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange351Keys : erdos1011PriceS9A6L5EdgeRange351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange351Domain 351 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange351Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 355) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange351Keys erdos1011PriceS9A6L5EdgeRange351Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange351
