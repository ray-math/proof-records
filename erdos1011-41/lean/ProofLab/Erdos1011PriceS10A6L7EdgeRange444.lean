import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange444Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange444Table : List Erdos1011PriceWitness := [
  ⟨444, 4, 6, 6, 44⟩,
  ⟨444, 8, 6, 6, 44⟩,
  ⟨444, 16, 6, 6, 44⟩,
  ⟨444, 20, 6, 8, 70⟩,
  ⟨444, 32, 6, 6, 44⟩,
  ⟨444, 36, 6, 6, 70⟩,
  ⟨444, 40, 6, 8, 70⟩,
  ⟨444, 128, 6, 6, 44⟩,
  ⟨444, 132, 6, 8, 70⟩,
  ⟨444, 136, 6, 8, 70⟩,
  ⟨444, 144, 6, 8, 70⟩,
  ⟨444, 148, 6, 8, 88⟩,
  ⟨444, 160, 6, 8, 70⟩,
  ⟨444, 164, 6, 8, 86⟩,
  ⟨444, 168, 6, 8, 88⟩,
  ⟨444, 256, 6, 6, 44⟩,
  ⟨444, 260, 6, 8, 70⟩,
  ⟨444, 264, 6, 8, 70⟩,
  ⟨444, 272, 6, 8, 70⟩,
  ⟨444, 276, 6, 8, 88⟩,
  ⟨444, 288, 6, 8, 70⟩,
  ⟨444, 292, 6, 8, 86⟩,
  ⟨444, 296, 6, 8, 88⟩,
  ⟨444, 384, 6, 8, 70⟩,
  ⟨444, 388, 6, 8, 88⟩,
  ⟨444, 392, 4, 10, 88⟩,
  ⟨444, 400, 4, 10, 88⟩,
  ⟨444, 404, 4, 10, 94⟩,
  ⟨444, 416, 6, 8, 88⟩,
  ⟨444, 420, 6, 10, 94⟩,
  ⟨444, 424, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange444Keys : erdos1011PriceS10A6L7EdgeRange444Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange444Domain 444 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange444Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange444Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange444 {R J : Nat}
    (hR : 444 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange444Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange444Keys erdos1011PriceS10A6L7EdgeRange444Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange444
