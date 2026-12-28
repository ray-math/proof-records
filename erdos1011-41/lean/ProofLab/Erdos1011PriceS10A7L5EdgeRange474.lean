import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange474Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 8, 4, 52⟩,
  ⟨474, 8, 8, 6, 54⟩,
  ⟨474, 10, 8, 6, 86⟩,
  ⟨474, 16, 8, 6, 54⟩,
  ⟨474, 18, 8, 6, 86⟩,
  ⟨474, 64, 8, 8, 54⟩,
  ⟨474, 66, 8, 8, 86⟩,
  ⟨474, 72, 8, 8, 88⟩,
  ⟨474, 74, 8, 8, 106⟩,
  ⟨474, 80, 8, 8, 88⟩,
  ⟨474, 82, 8, 8, 106⟩,
  ⟨474, 128, 8, 8, 54⟩,
  ⟨474, 130, 8, 8, 86⟩,
  ⟨474, 136, 8, 8, 88⟩,
  ⟨474, 138, 8, 8, 106⟩,
  ⟨474, 144, 8, 8, 88⟩,
  ⟨474, 146, 8, 8, 106⟩,
  ⟨474, 192, 6, 10, 86⟩,
  ⟨474, 194, 6, 10, 102⟩,
  ⟨474, 200, 6, 10, 102⟩,
  ⟨474, 202, 6, 10, 108⟩,
  ⟨474, 208, 6, 10, 102⟩,
  ⟨474, 210, 6, 10, 108⟩,
  ⟨474, 256, 8, 8, 54⟩,
  ⟨474, 258, 8, 8, 86⟩,
  ⟨474, 264, 8, 8, 88⟩,
  ⟨474, 266, 8, 8, 106⟩,
  ⟨474, 272, 8, 8, 88⟩,
  ⟨474, 274, 8, 8, 106⟩,
  ⟨474, 320, 6, 10, 86⟩,
  ⟨474, 322, 6, 10, 102⟩,
  ⟨474, 328, 6, 10, 102⟩,
  ⟨474, 330, 6, 10, 108⟩,
  ⟨474, 336, 6, 10, 102⟩,
  ⟨474, 338, 6, 10, 108⟩,
  ⟨474, 384, 6, 10, 86⟩,
  ⟨474, 386, 6, 10, 102⟩,
  ⟨474, 392, 6, 10, 102⟩,
  ⟨474, 394, 6, 10, 108⟩,
  ⟨474, 400, 6, 10, 102⟩,
  ⟨474, 402, 6, 10, 108⟩,
  ⟨474, 448, 4, 12, 96⟩,
  ⟨474, 450, 4, 12, 102⟩,
  ⟨474, 456, 4, 12, 96⟩,
  ⟨474, 458, 4, 12, 96⟩,
  ⟨474, 464, 4, 12, 96⟩,
  ⟨474, 466, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange474Keys : erdos1011PriceS10A7L5EdgeRange474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange474Domain 474 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange474Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 475) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange474Keys erdos1011PriceS10A7L5EdgeRange474Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange474
