import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange474Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 8, 4, 50⟩,
  ⟨474, 8, 8, 6, 52⟩,
  ⟨474, 10, 8, 6, 84⟩,
  ⟨474, 16, 8, 6, 52⟩,
  ⟨474, 18, 8, 6, 82⟩,
  ⟨474, 64, 8, 4, 50⟩,
  ⟨474, 66, 8, 6, 80⟩,
  ⟨474, 72, 8, 6, 82⟩,
  ⟨474, 74, 8, 6, 100⟩,
  ⟨474, 80, 8, 6, 84⟩,
  ⟨474, 82, 8, 6, 100⟩,
  ⟨474, 128, 8, 8, 52⟩,
  ⟨474, 130, 6, 8, 82⟩,
  ⟨474, 136, 6, 8, 82⟩,
  ⟨474, 138, 6, 8, 98⟩,
  ⟨474, 144, 6, 8, 82⟩,
  ⟨474, 146, 6, 8, 96⟩,
  ⟨474, 192, 6, 8, 82⟩,
  ⟨474, 194, 6, 8, 96⟩,
  ⟨474, 200, 6, 8, 96⟩,
  ⟨474, 202, 6, 8, 102⟩,
  ⟨474, 208, 6, 8, 98⟩,
  ⟨474, 210, 6, 8, 102⟩,
  ⟨474, 256, 8, 8, 52⟩,
  ⟨474, 258, 6, 8, 82⟩,
  ⟨474, 264, 6, 8, 82⟩,
  ⟨474, 266, 6, 8, 98⟩,
  ⟨474, 272, 6, 8, 82⟩,
  ⟨474, 274, 6, 8, 96⟩,
  ⟨474, 320, 6, 8, 82⟩,
  ⟨474, 322, 6, 8, 96⟩,
  ⟨474, 328, 6, 8, 96⟩,
  ⟨474, 330, 6, 8, 102⟩,
  ⟨474, 336, 6, 8, 98⟩,
  ⟨474, 338, 6, 8, 102⟩,
  ⟨474, 384, 6, 10, 74⟩,
  ⟨474, 386, 4, 10, 90⟩,
  ⟨474, 392, 4, 10, 84⟩,
  ⟨474, 394, 4, 10, 90⟩,
  ⟨474, 400, 4, 10, 84⟩,
  ⟨474, 402, 4, 10, 88⟩,
  ⟨474, 448, 4, 10, 90⟩,
  ⟨474, 450, 4, 10, 94⟩,
  ⟨474, 456, 4, 10, 88⟩,
  ⟨474, 458, 4, 10, 88⟩,
  ⟨474, 464, 4, 10, 90⟩,
  ⟨474, 466, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange474Keys : erdos1011PriceS10A6L7EdgeRange474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange474Domain 474 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange474Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 475) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange474Keys erdos1011PriceS10A6L7EdgeRange474Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange474
