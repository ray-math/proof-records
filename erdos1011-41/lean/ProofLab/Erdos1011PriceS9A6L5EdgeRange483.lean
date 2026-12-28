import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange483Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange483Table : List Erdos1011PriceWitness := [
  ⟨483, 1, 4, 4, 32⟩,
  ⟨483, 2, 4, 4, 32⟩,
  ⟨483, 32, 4, 4, 32⟩,
  ⟨483, 33, 4, 6, 50⟩,
  ⟨483, 34, 4, 6, 50⟩,
  ⟨483, 64, 4, 4, 32⟩,
  ⟨483, 65, 4, 6, 50⟩,
  ⟨483, 66, 4, 6, 50⟩,
  ⟨483, 96, 4, 6, 50⟩,
  ⟨483, 97, 4, 6, 64⟩,
  ⟨483, 98, 4, 6, 64⟩,
  ⟨483, 128, 4, 4, 32⟩,
  ⟨483, 129, 4, 6, 50⟩,
  ⟨483, 130, 4, 6, 50⟩,
  ⟨483, 160, 4, 6, 50⟩,
  ⟨483, 161, 4, 6, 64⟩,
  ⟨483, 162, 4, 6, 64⟩,
  ⟨483, 192, 4, 6, 50⟩,
  ⟨483, 193, 4, 6, 64⟩,
  ⟨483, 194, 4, 6, 64⟩,
  ⟨483, 224, 3, 8, 64⟩,
  ⟨483, 225, 3, 9, 71⟩,
  ⟨483, 226, 3, 9, 71⟩,
  ⟨483, 256, 4, 4, 32⟩,
  ⟨483, 257, 4, 6, 50⟩,
  ⟨483, 258, 4, 6, 50⟩,
  ⟨483, 288, 4, 6, 50⟩,
  ⟨483, 289, 4, 6, 64⟩,
  ⟨483, 290, 4, 6, 64⟩,
  ⟨483, 320, 4, 6, 50⟩,
  ⟨483, 321, 4, 6, 64⟩,
  ⟨483, 322, 4, 6, 64⟩,
  ⟨483, 352, 3, 8, 64⟩,
  ⟨483, 353, 3, 9, 71⟩,
  ⟨483, 354, 3, 9, 71⟩,
  ⟨483, 384, 4, 6, 50⟩,
  ⟨483, 385, 4, 6, 64⟩,
  ⟨483, 386, 4, 6, 64⟩,
  ⟨483, 416, 3, 8, 64⟩,
  ⟨483, 417, 3, 9, 71⟩,
  ⟨483, 418, 3, 9, 71⟩,
  ⟨483, 448, 3, 8, 64⟩,
  ⟨483, 449, 3, 9, 71⟩,
  ⟨483, 450, 3, 9, 71⟩,
  ⟨483, 480, 2, 10, 66⟩,
  ⟨483, 481, 0, 10, 70⟩,
  ⟨483, 482, 0, 10, 70⟩,
  ⟨484, 4, 6, 4, 28⟩,
  ⟨484, 32, 6, 6, 30⟩,
  ⟨484, 36, 6, 6, 48⟩,
  ⟨484, 64, 6, 6, 30⟩,
  ⟨484, 68, 6, 6, 48⟩,
  ⟨484, 96, 4, 8, 52⟩,
  ⟨484, 100, 4, 8, 60⟩,
  ⟨484, 128, 6, 6, 30⟩,
  ⟨484, 132, 6, 6, 48⟩,
  ⟨484, 160, 4, 8, 52⟩,
  ⟨484, 164, 4, 8, 60⟩,
  ⟨484, 192, 4, 8, 52⟩,
  ⟨484, 196, 4, 8, 60⟩,
  ⟨484, 224, 4, 8, 60⟩,
  ⟨484, 228, 4, 10, 62⟩,
  ⟨484, 256, 6, 6, 30⟩,
  ⟨484, 260, 6, 6, 48⟩,
  ⟨484, 288, 4, 8, 52⟩,
  ⟨484, 292, 4, 8, 60⟩,
  ⟨484, 320, 4, 8, 52⟩,
  ⟨484, 324, 4, 8, 60⟩,
  ⟨484, 352, 4, 8, 60⟩,
  ⟨484, 356, 4, 10, 62⟩,
  ⟨484, 384, 4, 8, 52⟩,
  ⟨484, 388, 4, 8, 60⟩,
  ⟨484, 416, 4, 8, 60⟩,
  ⟨484, 420, 4, 10, 62⟩,
  ⟨484, 448, 4, 8, 60⟩,
  ⟨484, 452, 4, 10, 62⟩,
  ⟨484, 480, 0, 12, 58⟩,
  ⟨484, 484, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange483Keys : erdos1011PriceS9A6L5EdgeRange483Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange483Domain 483 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange483Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange483Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange483 {R J : Nat}
    (hR : 483 ≤ R ∧ R < 485) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange483Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange483Keys erdos1011PriceS9A6L5EdgeRange483Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange483
