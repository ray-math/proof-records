import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange429Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange429Table : List Erdos1011PriceWitness := [
  ⟨429, 1, 8, 4, 50⟩,
  ⟨429, 4, 8, 6, 52⟩,
  ⟨429, 5, 8, 6, 84⟩,
  ⟨429, 8, 8, 6, 52⟩,
  ⟨429, 9, 8, 6, 82⟩,
  ⟨429, 32, 8, 4, 50⟩,
  ⟨429, 33, 8, 6, 80⟩,
  ⟨429, 36, 8, 6, 82⟩,
  ⟨429, 37, 8, 6, 100⟩,
  ⟨429, 40, 8, 6, 84⟩,
  ⟨429, 41, 8, 6, 100⟩,
  ⟨429, 128, 8, 8, 52⟩,
  ⟨429, 129, 6, 8, 82⟩,
  ⟨429, 132, 6, 8, 82⟩,
  ⟨429, 133, 6, 8, 98⟩,
  ⟨429, 136, 6, 8, 82⟩,
  ⟨429, 137, 6, 8, 96⟩,
  ⟨429, 160, 6, 8, 82⟩,
  ⟨429, 161, 6, 8, 96⟩,
  ⟨429, 164, 6, 8, 96⟩,
  ⟨429, 165, 6, 8, 102⟩,
  ⟨429, 168, 6, 8, 98⟩,
  ⟨429, 169, 6, 8, 102⟩,
  ⟨429, 256, 8, 8, 52⟩,
  ⟨429, 257, 6, 8, 82⟩,
  ⟨429, 260, 6, 8, 82⟩,
  ⟨429, 261, 6, 8, 98⟩,
  ⟨429, 264, 6, 8, 82⟩,
  ⟨429, 265, 6, 8, 96⟩,
  ⟨429, 288, 6, 8, 82⟩,
  ⟨429, 289, 6, 8, 96⟩,
  ⟨429, 292, 6, 8, 96⟩,
  ⟨429, 293, 6, 8, 102⟩,
  ⟨429, 296, 6, 8, 98⟩,
  ⟨429, 297, 6, 8, 102⟩,
  ⟨429, 384, 6, 10, 74⟩,
  ⟨429, 385, 4, 10, 90⟩,
  ⟨429, 388, 4, 10, 84⟩,
  ⟨429, 389, 4, 10, 90⟩,
  ⟨429, 392, 4, 10, 84⟩,
  ⟨429, 393, 4, 10, 88⟩,
  ⟨429, 416, 4, 10, 90⟩,
  ⟨429, 417, 4, 10, 94⟩,
  ⟨429, 420, 4, 10, 88⟩,
  ⟨429, 421, 4, 10, 88⟩,
  ⟨429, 424, 4, 10, 90⟩,
  ⟨429, 425, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange429Keys : erdos1011PriceS10A6L7EdgeRange429Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange429Domain 429 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange429Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange429Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange429 {R J : Nat}
    (hR : 429 ≤ R ∧ R < 430) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange429Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange429Keys erdos1011PriceS10A6L7EdgeRange429Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange429
