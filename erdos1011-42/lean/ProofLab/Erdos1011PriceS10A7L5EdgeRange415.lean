import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange415Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange415Table : List Erdos1011PriceWitness := [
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
  ⟨415, 133, 6, 10, 112⟩,
  ⟨415, 136, 6, 8, 88⟩,
  ⟨415, 137, 6, 10, 112⟩,
  ⟨415, 138, 6, 10, 112⟩,
  ⟨415, 144, 6, 8, 88⟩,
  ⟨415, 146, 6, 10, 112⟩,
  ⟨415, 148, 6, 10, 112⟩,
  ⟨415, 256, 6, 6, 56⟩,
  ⟨415, 257, 6, 8, 88⟩,
  ⟨415, 258, 6, 8, 88⟩,
  ⟨415, 260, 6, 8, 88⟩,
  ⟨415, 261, 6, 10, 112⟩,
  ⟨415, 264, 6, 8, 88⟩,
  ⟨415, 265, 6, 10, 112⟩,
  ⟨415, 266, 6, 10, 112⟩,
  ⟨415, 272, 6, 8, 88⟩,
  ⟨415, 274, 6, 10, 112⟩,
  ⟨415, 276, 6, 10, 112⟩,
  ⟨415, 384, 6, 8, 88⟩,
  ⟨415, 385, 6, 10, 112⟩,
  ⟨415, 386, 6, 10, 112⟩,
  ⟨415, 388, 6, 10, 112⟩,
  ⟨415, 389, 5, 12, 128⟩,
  ⟨415, 392, 6, 10, 112⟩,
  ⟨415, 393, 5, 12, 128⟩,
  ⟨415, 394, 5, 12, 128⟩,
  ⟨415, 400, 6, 10, 112⟩,
  ⟨415, 402, 5, 12, 128⟩,
  ⟨415, 404, 5, 12, 128⟩,
  ⟨416, 32, 10, 10, 30⟩,
  ⟨416, 128, 10, 10, 30⟩,
  ⟨416, 160, 10, 12, 44⟩,
  ⟨416, 256, 10, 10, 30⟩,
  ⟨416, 288, 10, 12, 44⟩,
  ⟨416, 384, 10, 12, 44⟩,
  ⟨416, 416, 0, 14, 42⟩,
  ⟨417, 1, 10, 8, 38⟩,
  ⟨417, 32, 10, 10, 40⟩,
  ⟨417, 33, 10, 10, 60⟩,
  ⟨417, 128, 10, 10, 40⟩,
  ⟨417, 129, 10, 10, 60⟩,
  ⟨417, 160, 8, 12, 62⟩,
  ⟨417, 161, 8, 12, 66⟩,
  ⟨417, 256, 10, 10, 40⟩,
  ⟨417, 257, 10, 10, 60⟩,
  ⟨417, 288, 8, 12, 62⟩,
  ⟨417, 289, 8, 12, 66⟩,
  ⟨417, 384, 8, 12, 62⟩,
  ⟨417, 385, 8, 12, 66⟩,
  ⟨417, 416, 6, 12, 64⟩,
  ⟨417, 417, 0, 14, 56⟩,
  ⟨418, 2, 10, 8, 38⟩,
  ⟨418, 32, 10, 10, 40⟩,
  ⟨418, 34, 10, 10, 60⟩,
  ⟨418, 128, 10, 10, 40⟩,
  ⟨418, 130, 10, 10, 60⟩,
  ⟨418, 160, 8, 12, 62⟩,
  ⟨418, 162, 8, 12, 66⟩,
  ⟨418, 256, 10, 10, 40⟩,
  ⟨418, 258, 10, 10, 60⟩,
  ⟨418, 288, 8, 12, 62⟩,
  ⟨418, 290, 8, 12, 66⟩,
  ⟨418, 384, 8, 12, 62⟩,
  ⟨418, 386, 8, 12, 66⟩,
  ⟨418, 416, 6, 12, 64⟩,
  ⟨418, 418, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange415Keys : erdos1011PriceS10A7L5EdgeRange415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange415Domain 415 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange415Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 419) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange415Keys erdos1011PriceS10A7L5EdgeRange415Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange415
