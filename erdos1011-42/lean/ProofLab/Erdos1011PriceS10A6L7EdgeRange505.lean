import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange505Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 6, 4, 42⟩,
  ⟨505, 8, 6, 4, 42⟩,
  ⟨505, 9, 4, 6, 72⟩,
  ⟨505, 16, 6, 6, 42⟩,
  ⟨505, 17, 4, 6, 72⟩,
  ⟨505, 32, 6, 6, 42⟩,
  ⟨505, 33, 4, 6, 72⟩,
  ⟨505, 40, 4, 6, 72⟩,
  ⟨505, 41, 4, 6, 88⟩,
  ⟨505, 64, 6, 6, 42⟩,
  ⟨505, 72, 4, 6, 72⟩,
  ⟨505, 80, 4, 6, 72⟩,
  ⟨505, 128, 6, 6, 42⟩,
  ⟨505, 129, 4, 6, 72⟩,
  ⟨505, 136, 4, 6, 72⟩,
  ⟨505, 137, 4, 6, 88⟩,
  ⟨505, 144, 4, 6, 72⟩,
  ⟨505, 145, 4, 8, 88⟩,
  ⟨505, 160, 4, 6, 72⟩,
  ⟨505, 161, 4, 8, 88⟩,
  ⟨505, 168, 4, 8, 88⟩,
  ⟨505, 169, 4, 8, 98⟩,
  ⟨505, 192, 4, 6, 72⟩,
  ⟨505, 200, 4, 8, 88⟩,
  ⟨505, 208, 4, 8, 88⟩,
  ⟨505, 256, 6, 6, 42⟩,
  ⟨505, 257, 4, 6, 72⟩,
  ⟨505, 264, 4, 6, 72⟩,
  ⟨505, 265, 4, 6, 88⟩,
  ⟨505, 272, 4, 6, 72⟩,
  ⟨505, 273, 4, 8, 88⟩,
  ⟨505, 288, 4, 6, 72⟩,
  ⟨505, 289, 4, 8, 88⟩,
  ⟨505, 296, 4, 8, 88⟩,
  ⟨505, 297, 4, 8, 98⟩,
  ⟨505, 320, 4, 6, 72⟩,
  ⟨505, 328, 4, 8, 88⟩,
  ⟨505, 336, 4, 8, 88⟩,
  ⟨505, 384, 4, 6, 72⟩,
  ⟨505, 385, 4, 8, 88⟩,
  ⟨505, 392, 4, 8, 88⟩,
  ⟨505, 393, 4, 8, 98⟩,
  ⟨505, 400, 4, 8, 88⟩,
  ⟨505, 401, 4, 10, 100⟩,
  ⟨505, 416, 4, 8, 88⟩,
  ⟨505, 417, 4, 10, 100⟩,
  ⟨505, 424, 4, 10, 100⟩,
  ⟨505, 425, 4, 10, 104⟩,
  ⟨505, 448, 4, 8, 88⟩,
  ⟨505, 456, 4, 10, 100⟩,
  ⟨505, 464, 4, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange505Keys : erdos1011PriceS10A6L7EdgeRange505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange505Domain 505 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange505Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange505Keys erdos1011PriceS10A6L7EdgeRange505Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange505
