import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range422Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range422Table : List Erdos1011PriceWitness := [
  ⟨422, 2, 8, 8, 46⟩,
  ⟨422, 4, 8, 8, 46⟩,
  ⟨422, 32, 8, 8, 46⟩,
  ⟨422, 34, 8, 10, 72⟩,
  ⟨422, 36, 8, 10, 72⟩,
  ⟨422, 128, 8, 8, 46⟩,
  ⟨422, 130, 8, 10, 72⟩,
  ⟨422, 132, 8, 10, 72⟩,
  ⟨422, 160, 8, 10, 70⟩,
  ⟨422, 162, 8, 10, 80⟩,
  ⟨422, 164, 8, 10, 80⟩,
  ⟨422, 256, 8, 8, 46⟩,
  ⟨422, 258, 8, 10, 72⟩,
  ⟨422, 260, 8, 10, 72⟩,
  ⟨422, 288, 8, 10, 70⟩,
  ⟨422, 290, 8, 10, 80⟩,
  ⟨422, 292, 8, 10, 80⟩,
  ⟨422, 384, 8, 10, 70⟩,
  ⟨422, 386, 8, 10, 80⟩,
  ⟨422, 388, 8, 10, 80⟩,
  ⟨422, 416, 6, 10, 74⟩,
  ⟨422, 418, 6, 10, 68⟩,
  ⟨422, 420, 6, 10, 68⟩,
  ⟨423, 1, 8, 6, 48⟩,
  ⟨423, 2, 8, 8, 48⟩,
  ⟨423, 4, 8, 6, 48⟩,
  ⟨423, 5, 6, 8, 80⟩,
  ⟨423, 32, 8, 8, 48⟩,
  ⟨423, 33, 6, 8, 80⟩,
  ⟨423, 34, 6, 8, 80⟩,
  ⟨423, 36, 6, 8, 80⟩,
  ⟨423, 37, 6, 8, 96⟩,
  ⟨423, 128, 8, 8, 48⟩,
  ⟨423, 129, 6, 8, 80⟩,
  ⟨423, 130, 6, 8, 80⟩,
  ⟨423, 132, 6, 8, 80⟩,
  ⟨423, 133, 6, 8, 96⟩,
  ⟨423, 160, 6, 8, 80⟩,
  ⟨423, 161, 6, 10, 94⟩,
  ⟨423, 162, 6, 10, 92⟩,
  ⟨423, 164, 6, 10, 94⟩,
  ⟨423, 165, 6, 10, 96⟩,
  ⟨423, 256, 8, 8, 48⟩,
  ⟨423, 257, 6, 8, 80⟩,
  ⟨423, 258, 6, 8, 80⟩,
  ⟨423, 260, 6, 8, 80⟩,
  ⟨423, 261, 6, 8, 96⟩,
  ⟨423, 288, 6, 8, 80⟩,
  ⟨423, 289, 6, 10, 94⟩,
  ⟨423, 290, 6, 10, 92⟩,
  ⟨423, 292, 6, 10, 94⟩,
  ⟨423, 293, 6, 10, 96⟩,
  ⟨423, 384, 6, 8, 80⟩,
  ⟨423, 385, 6, 10, 94⟩,
  ⟨423, 386, 6, 10, 92⟩,
  ⟨423, 388, 6, 10, 94⟩,
  ⟨423, 389, 6, 10, 96⟩,
  ⟨423, 416, 6, 10, 92⟩,
  ⟨423, 417, 6, 10, 94⟩,
  ⟨423, 418, 4, 10, 92⟩,
  ⟨423, 420, 6, 10, 94⟩,
  ⟨423, 421, 6, 10, 84⟩,
  ⟨424, 8, 10, 8, 38⟩,
  ⟨424, 32, 10, 10, 40⟩,
  ⟨424, 40, 10, 10, 60⟩,
  ⟨424, 128, 10, 10, 40⟩,
  ⟨424, 136, 10, 10, 60⟩,
  ⟨424, 160, 8, 10, 58⟩,
  ⟨424, 168, 8, 10, 60⟩,
  ⟨424, 256, 10, 10, 40⟩,
  ⟨424, 264, 10, 10, 60⟩,
  ⟨424, 288, 8, 10, 58⟩,
  ⟨424, 296, 8, 10, 60⟩,
  ⟨424, 384, 8, 10, 58⟩,
  ⟨424, 392, 8, 10, 60⟩,
  ⟨424, 416, 6, 10, 52⟩,
  ⟨424, 424, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range422Keys : erdos1011PriceS10A5L5Range422Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range422Domain 422 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range422Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range422Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range422 {R J : Nat}
    (hR : 422 ≤ R ∧ R < 425) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range422Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range422Keys erdos1011PriceS10A5L5Range422Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range422
