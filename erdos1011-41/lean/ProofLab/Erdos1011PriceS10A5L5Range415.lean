import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range415Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 6, 6, 56⟩,
  ⟨415, 2, 6, 6, 56⟩,
  ⟨415, 4, 6, 6, 56⟩,
  ⟨415, 5, 6, 8, 88⟩,
  ⟨415, 8, 6, 6, 56⟩,
  ⟨415, 9, 6, 8, 88⟩,
  ⟨415, 10, 6, 8, 88⟩,
  ⟨415, 16, 6, 6, 56⟩,
  ⟨415, 18, 6, 8, 88⟩,
  ⟨415, 20, 6, 8, 88⟩,
  ⟨415, 128, 6, 6, 56⟩,
  ⟨415, 129, 6, 8, 88⟩,
  ⟨415, 130, 6, 8, 88⟩,
  ⟨415, 132, 6, 8, 88⟩,
  ⟨415, 133, 6, 10, 110⟩,
  ⟨415, 136, 6, 8, 88⟩,
  ⟨415, 137, 6, 10, 110⟩,
  ⟨415, 138, 6, 10, 110⟩,
  ⟨415, 144, 6, 8, 88⟩,
  ⟨415, 146, 6, 10, 110⟩,
  ⟨415, 148, 6, 10, 110⟩,
  ⟨415, 256, 6, 6, 56⟩,
  ⟨415, 257, 6, 8, 88⟩,
  ⟨415, 258, 6, 8, 88⟩,
  ⟨415, 260, 6, 8, 88⟩,
  ⟨415, 261, 6, 10, 110⟩,
  ⟨415, 264, 6, 8, 88⟩,
  ⟨415, 265, 6, 10, 110⟩,
  ⟨415, 266, 6, 10, 110⟩,
  ⟨415, 272, 6, 8, 88⟩,
  ⟨415, 274, 6, 10, 110⟩,
  ⟨415, 276, 6, 10, 110⟩,
  ⟨415, 384, 6, 8, 88⟩,
  ⟨415, 385, 6, 10, 110⟩,
  ⟨415, 386, 6, 10, 110⟩,
  ⟨415, 388, 6, 10, 110⟩,
  ⟨415, 389, 5, 10, 118⟩,
  ⟨415, 392, 6, 10, 110⟩,
  ⟨415, 393, 5, 10, 118⟩,
  ⟨415, 394, 5, 10, 118⟩,
  ⟨415, 400, 6, 10, 110⟩,
  ⟨415, 402, 5, 10, 118⟩,
  ⟨415, 404, 5, 10, 118⟩,
  ⟨416, 32, 10, 10, 30⟩,
  ⟨416, 128, 10, 10, 30⟩,
  ⟨416, 160, 10, 10, 40⟩,
  ⟨416, 256, 10, 10, 30⟩,
  ⟨416, 288, 10, 10, 40⟩,
  ⟨416, 384, 10, 10, 40⟩,
  ⟨416, 416, 0, 10, 30⟩,
  ⟨417, 1, 10, 8, 38⟩,
  ⟨417, 32, 10, 10, 40⟩,
  ⟨417, 33, 10, 10, 60⟩,
  ⟨417, 128, 10, 10, 40⟩,
  ⟨417, 129, 10, 10, 60⟩,
  ⟨417, 160, 8, 10, 58⟩,
  ⟨417, 161, 8, 10, 60⟩,
  ⟨417, 256, 10, 10, 40⟩,
  ⟨417, 257, 10, 10, 60⟩,
  ⟨417, 288, 8, 10, 58⟩,
  ⟨417, 289, 8, 10, 60⟩,
  ⟨417, 384, 8, 10, 58⟩,
  ⟨417, 385, 8, 10, 60⟩,
  ⟨417, 416, 6, 10, 52⟩,
  ⟨417, 417, 0, 10, 40⟩,
  ⟨418, 2, 10, 8, 38⟩,
  ⟨418, 32, 10, 10, 40⟩,
  ⟨418, 34, 10, 10, 60⟩,
  ⟨418, 128, 10, 10, 40⟩,
  ⟨418, 130, 10, 10, 60⟩,
  ⟨418, 160, 8, 10, 58⟩,
  ⟨418, 162, 8, 10, 60⟩,
  ⟨418, 256, 10, 10, 40⟩,
  ⟨418, 258, 10, 10, 60⟩,
  ⟨418, 288, 8, 10, 58⟩,
  ⟨418, 290, 8, 10, 60⟩,
  ⟨418, 384, 8, 10, 58⟩,
  ⟨418, 386, 8, 10, 60⟩,
  ⟨418, 416, 6, 10, 52⟩,
  ⟨418, 418, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range415Keys : erdos1011PriceS10A5L5Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range415Domain 415 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 419) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range415Keys erdos1011PriceS10A5L5Range415Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range415
