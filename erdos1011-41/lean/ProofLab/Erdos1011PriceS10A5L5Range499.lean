import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range499Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range499Table : List Erdos1011PriceWitness := [
  ⟨499, 1, 6, 6, 42⟩,
  ⟨499, 2, 6, 4, 42⟩,
  ⟨499, 16, 6, 4, 42⟩,
  ⟨499, 18, 4, 6, 72⟩,
  ⟨499, 32, 6, 6, 42⟩,
  ⟨499, 33, 4, 6, 72⟩,
  ⟨499, 34, 4, 6, 72⟩,
  ⟨499, 48, 4, 6, 72⟩,
  ⟨499, 50, 4, 6, 88⟩,
  ⟨499, 64, 6, 6, 42⟩,
  ⟨499, 65, 4, 6, 72⟩,
  ⟨499, 66, 4, 6, 72⟩,
  ⟨499, 80, 4, 6, 72⟩,
  ⟨499, 82, 4, 6, 88⟩,
  ⟨499, 96, 4, 6, 72⟩,
  ⟨499, 97, 4, 8, 88⟩,
  ⟨499, 98, 4, 8, 88⟩,
  ⟨499, 112, 4, 8, 88⟩,
  ⟨499, 114, 4, 8, 98⟩,
  ⟨499, 128, 6, 6, 42⟩,
  ⟨499, 129, 4, 6, 72⟩,
  ⟨499, 130, 4, 6, 72⟩,
  ⟨499, 144, 4, 6, 72⟩,
  ⟨499, 146, 4, 6, 88⟩,
  ⟨499, 160, 4, 6, 72⟩,
  ⟨499, 161, 4, 8, 88⟩,
  ⟨499, 162, 4, 8, 88⟩,
  ⟨499, 176, 4, 8, 88⟩,
  ⟨499, 178, 4, 8, 98⟩,
  ⟨499, 192, 4, 6, 72⟩,
  ⟨499, 193, 4, 8, 88⟩,
  ⟨499, 194, 4, 8, 88⟩,
  ⟨499, 208, 4, 8, 88⟩,
  ⟨499, 210, 4, 8, 98⟩,
  ⟨499, 224, 4, 8, 88⟩,
  ⟨499, 225, 4, 10, 96⟩,
  ⟨499, 226, 4, 10, 98⟩,
  ⟨499, 240, 4, 10, 98⟩,
  ⟨499, 242, 4, 10, 98⟩,
  ⟨499, 256, 6, 6, 42⟩,
  ⟨499, 257, 4, 6, 72⟩,
  ⟨499, 258, 4, 6, 72⟩,
  ⟨499, 272, 4, 6, 72⟩,
  ⟨499, 274, 4, 6, 88⟩,
  ⟨499, 288, 4, 6, 72⟩,
  ⟨499, 289, 4, 8, 88⟩,
  ⟨499, 290, 4, 8, 88⟩,
  ⟨499, 304, 4, 8, 88⟩,
  ⟨499, 306, 4, 8, 98⟩,
  ⟨499, 320, 4, 6, 72⟩,
  ⟨499, 321, 4, 8, 88⟩,
  ⟨499, 322, 4, 8, 88⟩,
  ⟨499, 336, 4, 8, 88⟩,
  ⟨499, 338, 4, 8, 98⟩,
  ⟨499, 352, 4, 8, 88⟩,
  ⟨499, 353, 4, 10, 96⟩,
  ⟨499, 354, 4, 10, 98⟩,
  ⟨499, 368, 4, 10, 98⟩,
  ⟨499, 370, 4, 10, 98⟩,
  ⟨499, 384, 4, 6, 72⟩,
  ⟨499, 385, 4, 8, 88⟩,
  ⟨499, 386, 4, 8, 88⟩,
  ⟨499, 400, 4, 8, 88⟩,
  ⟨499, 402, 4, 8, 98⟩,
  ⟨499, 416, 4, 8, 88⟩,
  ⟨499, 417, 4, 10, 96⟩,
  ⟨499, 418, 4, 10, 98⟩,
  ⟨499, 432, 4, 10, 98⟩,
  ⟨499, 434, 4, 10, 98⟩,
  ⟨499, 448, 4, 8, 88⟩,
  ⟨499, 449, 4, 10, 96⟩,
  ⟨499, 450, 4, 10, 98⟩,
  ⟨499, 464, 4, 10, 98⟩,
  ⟨499, 466, 4, 10, 98⟩,
  ⟨499, 480, 3, 10, 95⟩,
  ⟨499, 481, 2, 10, 88⟩,
  ⟨499, 482, 0, 10, 92⟩,
  ⟨499, 496, 0, 10, 92⟩]

theorem erdos1011PriceS10A5L5Range499Keys : erdos1011PriceS10A5L5Range499Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range499Domain 499 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range499Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range499Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range499 {R J : Nat}
    (hR : 499 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range499Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range499Keys erdos1011PriceS10A5L5Range499Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range499
