import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange469Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 8, 6, 52⟩,
  ⟨469, 4, 8, 4, 50⟩,
  ⟨469, 5, 8, 6, 84⟩,
  ⟨469, 16, 8, 4, 50⟩,
  ⟨469, 17, 8, 6, 82⟩,
  ⟨469, 20, 8, 6, 80⟩,
  ⟨469, 21, 8, 6, 100⟩,
  ⟨469, 64, 8, 6, 52⟩,
  ⟨469, 68, 8, 6, 82⟩,
  ⟨469, 80, 8, 6, 84⟩,
  ⟨469, 84, 8, 6, 100⟩,
  ⟨469, 128, 8, 8, 52⟩,
  ⟨469, 129, 6, 8, 82⟩,
  ⟨469, 132, 6, 8, 82⟩,
  ⟨469, 133, 6, 8, 98⟩,
  ⟨469, 144, 6, 8, 82⟩,
  ⟨469, 145, 6, 8, 96⟩,
  ⟨469, 148, 6, 8, 96⟩,
  ⟨469, 149, 6, 8, 102⟩,
  ⟨469, 192, 6, 8, 82⟩,
  ⟨469, 196, 6, 8, 96⟩,
  ⟨469, 208, 6, 8, 98⟩,
  ⟨469, 212, 6, 8, 102⟩,
  ⟨469, 256, 8, 8, 52⟩,
  ⟨469, 257, 6, 8, 82⟩,
  ⟨469, 260, 6, 8, 82⟩,
  ⟨469, 261, 6, 8, 98⟩,
  ⟨469, 272, 6, 8, 82⟩,
  ⟨469, 273, 6, 8, 96⟩,
  ⟨469, 276, 6, 8, 96⟩,
  ⟨469, 277, 6, 8, 102⟩,
  ⟨469, 320, 6, 8, 82⟩,
  ⟨469, 324, 6, 8, 96⟩,
  ⟨469, 336, 6, 8, 98⟩,
  ⟨469, 340, 6, 8, 102⟩,
  ⟨469, 384, 6, 10, 74⟩,
  ⟨469, 385, 4, 10, 84⟩,
  ⟨469, 388, 4, 10, 90⟩,
  ⟨469, 389, 4, 10, 90⟩,
  ⟨469, 400, 4, 10, 90⟩,
  ⟨469, 401, 4, 10, 88⟩,
  ⟨469, 404, 4, 10, 94⟩,
  ⟨469, 405, 4, 10, 88⟩,
  ⟨469, 448, 4, 10, 84⟩,
  ⟨469, 452, 4, 10, 88⟩,
  ⟨469, 464, 4, 10, 90⟩,
  ⟨469, 468, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange469Keys : erdos1011PriceS10A6L7EdgeRange469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange469Domain 469 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange469Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange469Keys erdos1011PriceS10A6L7EdgeRange469Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange469
