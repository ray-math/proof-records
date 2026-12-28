import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range415Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 6, 4, 42⟩,
  ⟨415, 2, 6, 6, 42⟩,
  ⟨415, 4, 6, 6, 42⟩,
  ⟨415, 5, 4, 6, 72⟩,
  ⟨415, 8, 6, 6, 42⟩,
  ⟨415, 9, 4, 6, 72⟩,
  ⟨415, 10, 4, 6, 72⟩,
  ⟨415, 16, 6, 4, 42⟩,
  ⟨415, 17, 4, 6, 72⟩,
  ⟨415, 18, 4, 6, 72⟩,
  ⟨415, 20, 4, 6, 72⟩,
  ⟨415, 21, 4, 6, 88⟩,
  ⟨415, 128, 6, 6, 42⟩,
  ⟨415, 129, 4, 6, 72⟩,
  ⟨415, 130, 4, 6, 72⟩,
  ⟨415, 132, 4, 6, 72⟩,
  ⟨415, 133, 4, 8, 88⟩,
  ⟨415, 136, 4, 6, 72⟩,
  ⟨415, 137, 4, 8, 88⟩,
  ⟨415, 138, 4, 8, 88⟩,
  ⟨415, 144, 4, 6, 72⟩,
  ⟨415, 145, 4, 6, 88⟩,
  ⟨415, 146, 4, 8, 88⟩,
  ⟨415, 148, 4, 8, 88⟩,
  ⟨415, 149, 4, 8, 98⟩,
  ⟨415, 256, 6, 6, 42⟩,
  ⟨415, 257, 4, 6, 72⟩,
  ⟨415, 258, 4, 6, 72⟩,
  ⟨415, 260, 4, 6, 72⟩,
  ⟨415, 261, 4, 8, 88⟩,
  ⟨415, 264, 4, 6, 72⟩,
  ⟨415, 265, 4, 8, 88⟩,
  ⟨415, 266, 4, 8, 88⟩,
  ⟨415, 272, 4, 6, 72⟩,
  ⟨415, 273, 4, 6, 88⟩,
  ⟨415, 274, 4, 8, 88⟩,
  ⟨415, 276, 4, 8, 88⟩,
  ⟨415, 277, 4, 8, 98⟩,
  ⟨415, 384, 4, 6, 72⟩,
  ⟨415, 385, 4, 8, 88⟩,
  ⟨415, 386, 4, 8, 88⟩,
  ⟨415, 388, 4, 8, 88⟩,
  ⟨415, 389, 4, 10, 98⟩,
  ⟨415, 392, 4, 8, 88⟩,
  ⟨415, 393, 4, 10, 98⟩,
  ⟨415, 394, 4, 10, 96⟩,
  ⟨415, 400, 4, 8, 88⟩,
  ⟨415, 401, 4, 8, 98⟩,
  ⟨415, 402, 4, 10, 98⟩,
  ⟨415, 404, 4, 10, 98⟩,
  ⟨415, 405, 4, 10, 98⟩,
  ⟨416, 32, 10, 8, 28⟩,
  ⟨416, 128, 10, 10, 30⟩,
  ⟨416, 160, 10, 10, 40⟩,
  ⟨416, 256, 10, 10, 30⟩,
  ⟨416, 288, 10, 10, 40⟩,
  ⟨416, 384, 8, 10, 36⟩,
  ⟨416, 416, 0, 10, 30⟩,
  ⟨417, 1, 10, 6, 38⟩,
  ⟨417, 32, 10, 6, 38⟩,
  ⟨417, 33, 10, 8, 56⟩,
  ⟨417, 128, 8, 10, 40⟩,
  ⟨417, 129, 8, 10, 58⟩,
  ⟨417, 160, 8, 10, 58⟩,
  ⟨417, 161, 8, 10, 60⟩,
  ⟨417, 256, 8, 10, 40⟩,
  ⟨417, 257, 8, 10, 58⟩,
  ⟨417, 288, 8, 10, 58⟩,
  ⟨417, 289, 8, 10, 60⟩,
  ⟨417, 384, 6, 10, 48⟩,
  ⟨417, 385, 6, 10, 50⟩,
  ⟨417, 416, 6, 10, 50⟩,
  ⟨417, 417, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range415Keys : erdos1011PriceS10A5L7Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range415Domain 415 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range415Keys erdos1011PriceS10A5L7Range415Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range415
