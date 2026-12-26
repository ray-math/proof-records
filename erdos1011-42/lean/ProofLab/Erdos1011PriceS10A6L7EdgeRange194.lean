import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange194Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange194Table : List Erdos1011PriceWitness := [
  ⟨194, 2, 10, 8, 36⟩,
  ⟨194, 64, 10, 8, 36⟩,
  ⟨194, 66, 10, 10, 46⟩,
  ⟨194, 128, 8, 12, 32⟩,
  ⟨194, 130, 8, 12, 42⟩,
  ⟨194, 192, 8, 12, 42⟩,
  ⟨194, 194, 0, 12, 36⟩,
  ⟨195, 1, 10, 10, 40⟩,
  ⟨195, 2, 10, 8, 40⟩,
  ⟨195, 64, 10, 8, 40⟩,
  ⟨195, 66, 10, 10, 60⟩,
  ⟨195, 128, 10, 10, 40⟩,
  ⟨195, 129, 8, 12, 60⟩,
  ⟨195, 130, 8, 10, 62⟩,
  ⟨195, 192, 8, 10, 62⟩,
  ⟨195, 194, 8, 12, 66⟩,
  ⟨196, 4, 10, 10, 34⟩,
  ⟨196, 64, 10, 10, 34⟩,
  ⟨196, 68, 10, 10, 44⟩,
  ⟨196, 128, 10, 12, 32⟩,
  ⟨196, 132, 8, 12, 44⟩,
  ⟨196, 192, 8, 12, 44⟩,
  ⟨196, 196, 0, 12, 36⟩,
  ⟨197, 1, 10, 8, 42⟩,
  ⟨197, 4, 10, 8, 40⟩,
  ⟨197, 5, 10, 10, 62⟩,
  ⟨197, 64, 10, 10, 42⟩,
  ⟨197, 68, 10, 10, 62⟩,
  ⟨197, 128, 8, 10, 42⟩,
  ⟨197, 129, 8, 10, 60⟩,
  ⟨197, 132, 8, 10, 60⟩,
  ⟨197, 133, 8, 12, 64⟩,
  ⟨197, 192, 8, 12, 58⟩,
  ⟨197, 196, 8, 12, 62⟩,
  ⟨198, 2, 10, 8, 42⟩,
  ⟨198, 4, 10, 10, 42⟩,
  ⟨198, 64, 10, 8, 40⟩,
  ⟨198, 66, 10, 10, 62⟩,
  ⟨198, 68, 10, 10, 62⟩,
  ⟨198, 128, 8, 10, 42⟩,
  ⟨198, 130, 8, 10, 60⟩,
  ⟨198, 132, 8, 12, 58⟩,
  ⟨198, 192, 8, 10, 60⟩,
  ⟨198, 194, 8, 12, 64⟩,
  ⟨198, 196, 8, 12, 62⟩,
  ⟨199, 1, 8, 8, 46⟩,
  ⟨199, 2, 8, 8, 46⟩,
  ⟨199, 4, 8, 8, 46⟩,
  ⟨199, 5, 8, 10, 72⟩,
  ⟨199, 64, 8, 8, 46⟩,
  ⟨199, 66, 8, 10, 72⟩,
  ⟨199, 68, 8, 8, 72⟩,
  ⟨199, 128, 8, 8, 46⟩,
  ⟨199, 129, 8, 10, 72⟩,
  ⟨199, 130, 8, 10, 72⟩,
  ⟨199, 132, 8, 10, 72⟩,
  ⟨199, 133, 8, 10, 86⟩,
  ⟨199, 192, 8, 10, 72⟩,
  ⟨199, 194, 8, 10, 86⟩,
  ⟨199, 196, 8, 10, 84⟩,
  ⟨200, 8, 10, 10, 34⟩,
  ⟨200, 64, 10, 10, 34⟩,
  ⟨200, 72, 10, 10, 44⟩,
  ⟨200, 128, 10, 12, 32⟩,
  ⟨200, 136, 8, 12, 44⟩,
  ⟨200, 192, 8, 12, 44⟩,
  ⟨200, 200, 0, 12, 36⟩,
  ⟨201, 1, 10, 10, 40⟩,
  ⟨201, 8, 10, 8, 40⟩,
  ⟨201, 9, 10, 10, 60⟩,
  ⟨201, 64, 10, 10, 40⟩,
  ⟨201, 72, 10, 10, 60⟩,
  ⟨201, 128, 10, 10, 40⟩,
  ⟨201, 129, 8, 10, 62⟩,
  ⟨201, 136, 8, 10, 62⟩,
  ⟨201, 137, 8, 12, 64⟩,
  ⟨201, 192, 8, 10, 62⟩,
  ⟨201, 200, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L7EdgeRange194Keys : erdos1011PriceS10A6L7EdgeRange194Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange194Domain 194 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange194Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange194Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange194 {R J : Nat}
    (hR : 194 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange194Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange194Keys erdos1011PriceS10A6L7EdgeRange194Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange194
