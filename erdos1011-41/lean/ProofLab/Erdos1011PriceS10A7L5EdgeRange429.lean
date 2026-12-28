import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange429Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 8, 4, 52⟩,
  ⟨429, 4, 8, 6, 54⟩,
  ⟨429, 5, 8, 6, 86⟩,
  ⟨429, 8, 8, 6, 54⟩,
  ⟨429, 9, 8, 6, 86⟩,
  ⟨429, 32, 8, 8, 54⟩,
  ⟨429, 33, 8, 8, 86⟩,
  ⟨429, 36, 8, 8, 88⟩,
  ⟨429, 37, 8, 8, 106⟩,
  ⟨429, 40, 8, 8, 88⟩,
  ⟨429, 41, 8, 8, 106⟩,
  ⟨429, 128, 8, 8, 54⟩,
  ⟨429, 129, 8, 8, 86⟩,
  ⟨429, 132, 8, 8, 88⟩,
  ⟨429, 133, 8, 8, 106⟩,
  ⟨429, 136, 8, 8, 88⟩,
  ⟨429, 137, 8, 8, 106⟩,
  ⟨429, 160, 6, 10, 86⟩,
  ⟨429, 161, 6, 10, 102⟩,
  ⟨429, 164, 6, 10, 102⟩,
  ⟨429, 165, 6, 10, 108⟩,
  ⟨429, 168, 6, 10, 102⟩,
  ⟨429, 169, 6, 10, 108⟩,
  ⟨429, 256, 8, 8, 54⟩,
  ⟨429, 257, 8, 8, 86⟩,
  ⟨429, 260, 8, 8, 88⟩,
  ⟨429, 261, 8, 8, 106⟩,
  ⟨429, 264, 8, 8, 88⟩,
  ⟨429, 265, 8, 8, 106⟩,
  ⟨429, 288, 6, 10, 86⟩,
  ⟨429, 289, 6, 10, 102⟩,
  ⟨429, 292, 6, 10, 102⟩,
  ⟨429, 293, 6, 10, 108⟩,
  ⟨429, 296, 6, 10, 102⟩,
  ⟨429, 297, 6, 10, 108⟩,
  ⟨429, 384, 6, 10, 86⟩,
  ⟨429, 385, 6, 10, 102⟩,
  ⟨429, 388, 6, 10, 102⟩,
  ⟨429, 389, 6, 10, 108⟩,
  ⟨429, 392, 6, 10, 102⟩,
  ⟨429, 393, 6, 10, 108⟩,
  ⟨429, 416, 4, 12, 96⟩,
  ⟨429, 417, 4, 12, 102⟩,
  ⟨429, 420, 4, 12, 96⟩,
  ⟨429, 421, 4, 12, 96⟩,
  ⟨429, 424, 4, 12, 96⟩,
  ⟨429, 425, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange429Keys : erdos1011PriceS10A7L5EdgeRange429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange429Domain 429 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange429Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange429Keys erdos1011PriceS10A7L5EdgeRange429Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange429
