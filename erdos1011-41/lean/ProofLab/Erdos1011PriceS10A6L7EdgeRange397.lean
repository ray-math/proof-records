import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange397Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 8, 6, 42⟩,
  ⟨397, 4, 8, 6, 44⟩,
  ⟨397, 5, 8, 8, 68⟩,
  ⟨397, 8, 8, 8, 44⟩,
  ⟨397, 9, 8, 8, 68⟩,
  ⟨397, 128, 8, 8, 44⟩,
  ⟨397, 129, 8, 8, 68⟩,
  ⟨397, 132, 8, 8, 70⟩,
  ⟨397, 133, 8, 10, 80⟩,
  ⟨397, 136, 8, 10, 70⟩,
  ⟨397, 137, 8, 10, 80⟩,
  ⟨397, 256, 8, 8, 44⟩,
  ⟨397, 257, 8, 8, 68⟩,
  ⟨397, 260, 8, 8, 70⟩,
  ⟨397, 261, 8, 10, 80⟩,
  ⟨397, 264, 8, 10, 70⟩,
  ⟨397, 265, 8, 10, 80⟩,
  ⟨397, 384, 6, 10, 64⟩,
  ⟨397, 385, 6, 10, 74⟩,
  ⟨397, 388, 6, 10, 74⟩,
  ⟨397, 389, 6, 10, 76⟩,
  ⟨397, 392, 6, 10, 74⟩,
  ⟨397, 393, 6, 10, 74⟩,
  ⟨398, 2, 8, 6, 40⟩,
  ⟨398, 4, 8, 8, 40⟩,
  ⟨398, 8, 8, 6, 40⟩,
  ⟨398, 10, 8, 8, 64⟩,
  ⟨398, 128, 8, 8, 40⟩,
  ⟨398, 130, 8, 8, 66⟩,
  ⟨398, 132, 6, 10, 66⟩,
  ⟨398, 136, 8, 8, 66⟩,
  ⟨398, 138, 6, 10, 78⟩,
  ⟨398, 256, 8, 8, 40⟩,
  ⟨398, 258, 8, 8, 66⟩,
  ⟨398, 260, 6, 10, 66⟩,
  ⟨398, 264, 8, 8, 66⟩,
  ⟨398, 266, 6, 10, 78⟩,
  ⟨398, 384, 6, 10, 66⟩,
  ⟨398, 386, 6, 10, 76⟩,
  ⟨398, 388, 6, 10, 76⟩,
  ⟨398, 392, 6, 10, 76⟩,
  ⟨398, 394, 6, 10, 78⟩,
  ⟨399, 1, 6, 6, 44⟩,
  ⟨399, 2, 6, 6, 44⟩,
  ⟨399, 4, 6, 6, 44⟩,
  ⟨399, 5, 6, 8, 70⟩,
  ⟨399, 8, 6, 6, 44⟩,
  ⟨399, 9, 6, 6, 70⟩,
  ⟨399, 10, 6, 8, 70⟩,
  ⟨399, 128, 6, 6, 44⟩,
  ⟨399, 129, 6, 8, 70⟩,
  ⟨399, 130, 6, 8, 70⟩,
  ⟨399, 132, 6, 8, 70⟩,
  ⟨399, 133, 6, 8, 88⟩,
  ⟨399, 136, 6, 8, 70⟩,
  ⟨399, 137, 6, 8, 86⟩,
  ⟨399, 138, 6, 8, 88⟩,
  ⟨399, 256, 6, 6, 44⟩,
  ⟨399, 257, 6, 8, 70⟩,
  ⟨399, 258, 6, 8, 70⟩,
  ⟨399, 260, 6, 8, 70⟩,
  ⟨399, 261, 6, 8, 88⟩,
  ⟨399, 264, 6, 8, 70⟩,
  ⟨399, 265, 6, 8, 86⟩,
  ⟨399, 266, 6, 8, 88⟩,
  ⟨399, 384, 6, 8, 70⟩,
  ⟨399, 385, 6, 8, 88⟩,
  ⟨399, 386, 4, 10, 88⟩,
  ⟨399, 388, 4, 10, 88⟩,
  ⟨399, 389, 4, 10, 94⟩,
  ⟨399, 392, 6, 8, 88⟩,
  ⟨399, 393, 6, 10, 94⟩,
  ⟨399, 394, 4, 10, 94⟩,
  ⟨400, 16, 10, 8, 28⟩,
  ⟨400, 128, 10, 10, 30⟩,
  ⟨400, 144, 10, 10, 40⟩,
  ⟨400, 256, 10, 10, 30⟩,
  ⟨400, 272, 10, 10, 40⟩,
  ⟨400, 384, 8, 12, 40⟩,
  ⟨400, 400, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange397Keys : erdos1011PriceS10A6L7EdgeRange397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange397Domain 397 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 401) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange397Keys erdos1011PriceS10A6L7EdgeRange397Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange397
