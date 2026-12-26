import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange446Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 6, 4, 42⟩,
  ⟨446, 4, 6, 6, 42⟩,
  ⟨446, 8, 6, 6, 42⟩,
  ⟨446, 10, 4, 6, 72⟩,
  ⟨446, 16, 6, 6, 42⟩,
  ⟨446, 18, 4, 6, 72⟩,
  ⟨446, 20, 4, 6, 72⟩,
  ⟨446, 32, 6, 4, 42⟩,
  ⟨446, 34, 4, 6, 72⟩,
  ⟨446, 36, 4, 6, 72⟩,
  ⟨446, 40, 4, 6, 72⟩,
  ⟨446, 42, 4, 6, 88⟩,
  ⟨446, 128, 6, 6, 42⟩,
  ⟨446, 130, 4, 6, 72⟩,
  ⟨446, 132, 4, 6, 72⟩,
  ⟨446, 136, 4, 6, 72⟩,
  ⟨446, 138, 4, 8, 88⟩,
  ⟨446, 144, 4, 6, 72⟩,
  ⟨446, 146, 4, 8, 88⟩,
  ⟨446, 148, 4, 8, 88⟩,
  ⟨446, 160, 4, 6, 72⟩,
  ⟨446, 162, 4, 6, 88⟩,
  ⟨446, 164, 4, 8, 88⟩,
  ⟨446, 168, 4, 8, 88⟩,
  ⟨446, 170, 4, 8, 98⟩,
  ⟨446, 256, 6, 6, 42⟩,
  ⟨446, 258, 4, 6, 72⟩,
  ⟨446, 260, 4, 6, 72⟩,
  ⟨446, 264, 4, 6, 72⟩,
  ⟨446, 266, 4, 8, 88⟩,
  ⟨446, 272, 4, 6, 72⟩,
  ⟨446, 274, 4, 8, 88⟩,
  ⟨446, 276, 4, 8, 88⟩,
  ⟨446, 288, 4, 6, 72⟩,
  ⟨446, 290, 4, 6, 88⟩,
  ⟨446, 292, 4, 8, 88⟩,
  ⟨446, 296, 4, 8, 88⟩,
  ⟨446, 298, 4, 8, 98⟩,
  ⟨446, 384, 4, 6, 72⟩,
  ⟨446, 386, 4, 8, 88⟩,
  ⟨446, 388, 4, 8, 88⟩,
  ⟨446, 392, 4, 8, 88⟩,
  ⟨446, 394, 4, 10, 100⟩,
  ⟨446, 400, 4, 8, 88⟩,
  ⟨446, 402, 4, 10, 100⟩,
  ⟨446, 404, 4, 10, 100⟩,
  ⟨446, 416, 4, 8, 88⟩,
  ⟨446, 418, 4, 8, 98⟩,
  ⟨446, 420, 4, 10, 100⟩,
  ⟨446, 424, 4, 10, 100⟩,
  ⟨446, 426, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange446Keys : erdos1011PriceS10A6L7EdgeRange446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange446Domain 446 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange446Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange446Keys erdos1011PriceS10A6L7EdgeRange446Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange446
