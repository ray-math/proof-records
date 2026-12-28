import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range433Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 8, 6, 42⟩,
  ⟨433, 16, 8, 8, 44⟩,
  ⟨433, 17, 8, 8, 68⟩,
  ⟨433, 32, 8, 6, 44⟩,
  ⟨433, 33, 8, 8, 68⟩,
  ⟨433, 128, 8, 8, 44⟩,
  ⟨433, 129, 8, 8, 68⟩,
  ⟨433, 144, 8, 10, 70⟩,
  ⟨433, 145, 8, 10, 80⟩,
  ⟨433, 160, 8, 8, 70⟩,
  ⟨433, 161, 8, 10, 80⟩,
  ⟨433, 256, 8, 8, 44⟩,
  ⟨433, 257, 8, 8, 68⟩,
  ⟨433, 272, 8, 10, 70⟩,
  ⟨433, 273, 8, 10, 80⟩,
  ⟨433, 288, 8, 8, 70⟩,
  ⟨433, 289, 8, 10, 80⟩,
  ⟨433, 384, 6, 10, 62⟩,
  ⟨433, 385, 6, 10, 72⟩,
  ⟨433, 400, 6, 10, 68⟩,
  ⟨433, 401, 6, 10, 66⟩,
  ⟨433, 416, 6, 10, 70⟩,
  ⟨433, 417, 6, 10, 68⟩,
  ⟨434, 2, 8, 6, 40⟩,
  ⟨434, 16, 8, 8, 40⟩,
  ⟨434, 18, 8, 8, 64⟩,
  ⟨434, 32, 8, 8, 40⟩,
  ⟨434, 34, 8, 8, 64⟩,
  ⟨434, 128, 8, 8, 40⟩,
  ⟨434, 130, 8, 8, 66⟩,
  ⟨434, 144, 8, 8, 68⟩,
  ⟨434, 146, 6, 10, 78⟩,
  ⟨434, 160, 8, 8, 68⟩,
  ⟨434, 162, 6, 10, 78⟩,
  ⟨434, 256, 8, 8, 40⟩,
  ⟨434, 258, 8, 8, 66⟩,
  ⟨434, 272, 8, 8, 68⟩,
  ⟨434, 274, 6, 10, 78⟩,
  ⟨434, 288, 8, 8, 68⟩,
  ⟨434, 290, 6, 10, 78⟩,
  ⟨434, 384, 6, 10, 66⟩,
  ⟨434, 386, 6, 10, 74⟩,
  ⟨434, 400, 6, 10, 72⟩,
  ⟨434, 402, 6, 10, 68⟩,
  ⟨434, 416, 6, 10, 72⟩,
  ⟨434, 418, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L7Range433Keys : erdos1011PriceS10A5L7Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range433Domain 433 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range433Keys erdos1011PriceS10A5L7Range433Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range433
