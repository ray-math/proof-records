import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange455Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange455Table : List Erdos1011PriceWitness := [
  ⟨455, 1, 6, 4, 36⟩,
  ⟨455, 2, 6, 6, 36⟩,
  ⟨455, 4, 6, 4, 36⟩,
  ⟨455, 5, 4, 6, 60⟩,
  ⟨455, 64, 6, 6, 36⟩,
  ⟨455, 65, 4, 6, 60⟩,
  ⟨455, 66, 4, 6, 60⟩,
  ⟨455, 68, 4, 6, 60⟩,
  ⟨455, 69, 4, 6, 72⟩,
  ⟨455, 128, 6, 6, 36⟩,
  ⟨455, 129, 4, 6, 60⟩,
  ⟨455, 130, 4, 6, 60⟩,
  ⟨455, 132, 4, 6, 60⟩,
  ⟨455, 133, 4, 6, 72⟩,
  ⟨455, 192, 4, 6, 60⟩,
  ⟨455, 193, 4, 8, 72⟩,
  ⟨455, 194, 4, 8, 72⟩,
  ⟨455, 196, 4, 8, 72⟩,
  ⟨455, 197, 4, 8, 78⟩,
  ⟨455, 256, 6, 6, 36⟩,
  ⟨455, 257, 4, 6, 60⟩,
  ⟨455, 258, 4, 6, 60⟩,
  ⟨455, 260, 4, 6, 60⟩,
  ⟨455, 261, 4, 6, 72⟩,
  ⟨455, 320, 4, 6, 60⟩,
  ⟨455, 321, 4, 8, 72⟩,
  ⟨455, 322, 4, 8, 72⟩,
  ⟨455, 324, 4, 8, 72⟩,
  ⟨455, 325, 4, 8, 78⟩,
  ⟨455, 384, 4, 6, 60⟩,
  ⟨455, 385, 4, 8, 72⟩,
  ⟨455, 386, 4, 8, 72⟩,
  ⟨455, 388, 4, 8, 72⟩,
  ⟨455, 389, 4, 8, 78⟩,
  ⟨455, 448, 4, 8, 72⟩,
  ⟨455, 449, 2, 10, 80⟩,
  ⟨455, 450, 2, 10, 78⟩,
  ⟨455, 452, 2, 10, 80⟩,
  ⟨455, 453, 2, 10, 80⟩,
  ⟨456, 8, 8, 6, 30⟩,
  ⟨456, 64, 8, 8, 32⟩,
  ⟨456, 72, 8, 8, 48⟩,
  ⟨456, 128, 8, 8, 32⟩,
  ⟨456, 136, 8, 8, 48⟩,
  ⟨456, 192, 6, 10, 50⟩,
  ⟨456, 200, 6, 10, 54⟩,
  ⟨456, 256, 8, 8, 32⟩,
  ⟨456, 264, 8, 8, 48⟩,
  ⟨456, 320, 6, 10, 50⟩,
  ⟨456, 328, 6, 10, 54⟩,
  ⟨456, 384, 6, 10, 50⟩,
  ⟨456, 392, 6, 10, 54⟩,
  ⟨456, 448, 4, 10, 52⟩,
  ⟨456, 456, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange455Keys : erdos1011PriceS9A6L5EdgeRange455Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange455Domain 455 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange455Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange455Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange455 {R J : Nat}
    (hR : 455 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange455Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange455Keys erdos1011PriceS9A6L5EdgeRange455Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange455
