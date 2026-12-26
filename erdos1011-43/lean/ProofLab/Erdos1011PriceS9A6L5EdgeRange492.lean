import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange492Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange492Table : List Erdos1011PriceWitness := [
  ⟨492, 4, 4, 4, 32⟩,
  ⟨492, 8, 4, 4, 32⟩,
  ⟨492, 32, 4, 4, 32⟩,
  ⟨492, 36, 4, 6, 50⟩,
  ⟨492, 40, 4, 6, 50⟩,
  ⟨492, 64, 4, 4, 32⟩,
  ⟨492, 68, 4, 6, 50⟩,
  ⟨492, 72, 4, 6, 50⟩,
  ⟨492, 96, 4, 6, 50⟩,
  ⟨492, 100, 4, 6, 64⟩,
  ⟨492, 104, 4, 6, 64⟩,
  ⟨492, 128, 4, 4, 32⟩,
  ⟨492, 132, 4, 6, 50⟩,
  ⟨492, 136, 4, 6, 50⟩,
  ⟨492, 160, 4, 6, 50⟩,
  ⟨492, 164, 4, 6, 64⟩,
  ⟨492, 168, 4, 6, 64⟩,
  ⟨492, 192, 4, 6, 50⟩,
  ⟨492, 196, 4, 6, 64⟩,
  ⟨492, 200, 4, 6, 64⟩,
  ⟨492, 224, 3, 8, 64⟩,
  ⟨492, 228, 3, 9, 71⟩,
  ⟨492, 232, 3, 9, 71⟩,
  ⟨492, 256, 4, 4, 32⟩,
  ⟨492, 260, 4, 6, 50⟩,
  ⟨492, 264, 4, 6, 50⟩,
  ⟨492, 288, 4, 6, 50⟩,
  ⟨492, 292, 4, 6, 64⟩,
  ⟨492, 296, 4, 6, 64⟩,
  ⟨492, 320, 4, 6, 50⟩,
  ⟨492, 324, 4, 6, 64⟩,
  ⟨492, 328, 4, 6, 64⟩,
  ⟨492, 352, 3, 8, 64⟩,
  ⟨492, 356, 3, 9, 71⟩,
  ⟨492, 360, 3, 9, 71⟩,
  ⟨492, 384, 4, 6, 50⟩,
  ⟨492, 388, 4, 6, 64⟩,
  ⟨492, 392, 4, 6, 64⟩,
  ⟨492, 416, 3, 8, 64⟩,
  ⟨492, 420, 3, 9, 71⟩,
  ⟨492, 424, 3, 9, 71⟩,
  ⟨492, 448, 3, 8, 64⟩,
  ⟨492, 452, 3, 9, 71⟩,
  ⟨492, 456, 3, 9, 71⟩,
  ⟨492, 480, 2, 10, 66⟩,
  ⟨492, 484, 0, 10, 70⟩,
  ⟨492, 488, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange492Keys : erdos1011PriceS9A6L5EdgeRange492Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange492Domain 492 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange492Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange492Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange492 {R J : Nat}
    (hR : 492 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange492Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange492Keys erdos1011PriceS9A6L5EdgeRange492Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange492
