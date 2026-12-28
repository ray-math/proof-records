import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange467Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange467Table : List Erdos1011PriceWitness := [
  ⟨467, 1, 6, 6, 36⟩,
  ⟨467, 2, 6, 4, 36⟩,
  ⟨467, 16, 6, 4, 36⟩,
  ⟨467, 18, 4, 6, 60⟩,
  ⟨467, 64, 6, 6, 36⟩,
  ⟨467, 65, 4, 6, 60⟩,
  ⟨467, 66, 4, 6, 60⟩,
  ⟨467, 80, 4, 6, 60⟩,
  ⟨467, 82, 4, 6, 72⟩,
  ⟨467, 128, 6, 6, 36⟩,
  ⟨467, 129, 4, 6, 60⟩,
  ⟨467, 130, 4, 6, 60⟩,
  ⟨467, 144, 4, 6, 60⟩,
  ⟨467, 146, 4, 6, 72⟩,
  ⟨467, 192, 4, 6, 60⟩,
  ⟨467, 193, 4, 8, 72⟩,
  ⟨467, 194, 4, 8, 72⟩,
  ⟨467, 208, 4, 8, 72⟩,
  ⟨467, 210, 4, 8, 78⟩,
  ⟨467, 256, 6, 6, 36⟩,
  ⟨467, 257, 4, 6, 60⟩,
  ⟨467, 258, 4, 6, 60⟩,
  ⟨467, 272, 4, 6, 60⟩,
  ⟨467, 274, 4, 6, 72⟩,
  ⟨467, 320, 4, 6, 60⟩,
  ⟨467, 321, 4, 8, 72⟩,
  ⟨467, 322, 4, 8, 72⟩,
  ⟨467, 336, 4, 8, 72⟩,
  ⟨467, 338, 4, 8, 78⟩,
  ⟨467, 384, 4, 6, 60⟩,
  ⟨467, 385, 4, 8, 72⟩,
  ⟨467, 386, 4, 8, 72⟩,
  ⟨467, 400, 4, 8, 72⟩,
  ⟨467, 402, 4, 8, 78⟩,
  ⟨467, 448, 4, 8, 72⟩,
  ⟨467, 449, 2, 10, 78⟩,
  ⟨467, 450, 2, 10, 80⟩,
  ⟨467, 464, 2, 10, 80⟩,
  ⟨467, 466, 2, 10, 80⟩,
  ⟨468, 4, 8, 4, 38⟩,
  ⟨468, 16, 8, 4, 38⟩,
  ⟨468, 20, 6, 6, 60⟩,
  ⟨468, 64, 6, 8, 40⟩,
  ⟨468, 68, 6, 8, 60⟩,
  ⟨468, 80, 6, 8, 60⟩,
  ⟨468, 84, 6, 8, 68⟩,
  ⟨468, 128, 6, 8, 40⟩,
  ⟨468, 132, 6, 8, 60⟩,
  ⟨468, 144, 6, 8, 60⟩,
  ⟨468, 148, 6, 8, 68⟩,
  ⟨468, 192, 6, 8, 60⟩,
  ⟨468, 196, 6, 8, 70⟩,
  ⟨468, 208, 6, 8, 70⟩,
  ⟨468, 212, 6, 10, 68⟩,
  ⟨468, 256, 6, 8, 40⟩,
  ⟨468, 260, 6, 8, 60⟩,
  ⟨468, 272, 6, 8, 60⟩,
  ⟨468, 276, 6, 8, 68⟩,
  ⟨468, 320, 6, 8, 60⟩,
  ⟨468, 324, 6, 8, 70⟩,
  ⟨468, 336, 6, 8, 70⟩,
  ⟨468, 340, 6, 10, 68⟩,
  ⟨468, 384, 6, 8, 60⟩,
  ⟨468, 388, 6, 8, 70⟩,
  ⟨468, 400, 6, 8, 70⟩,
  ⟨468, 404, 6, 10, 68⟩,
  ⟨468, 448, 3, 10, 62⟩,
  ⟨468, 452, 2, 10, 62⟩,
  ⟨468, 464, 2, 10, 62⟩,
  ⟨468, 468, 0, 10, 60⟩]

theorem erdos1011PriceS9A6L5EdgeRange467Keys : erdos1011PriceS9A6L5EdgeRange467Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange467Domain 467 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange467Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange467Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange467 {R J : Nat}
    (hR : 467 ≤ R ∧ R < 469) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange467Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange467Keys erdos1011PriceS9A6L5EdgeRange467Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange467
