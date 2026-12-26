import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range617Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range617Table : List Erdos1011PriceWitness := [
  ⟨617, 1, 10, 6, 48⟩,
  ⟨617, 8, 10, 6, 48⟩,
  ⟨617, 9, 8, 8, 76⟩,
  ⟨617, 32, 8, 10, 50⟩,
  ⟨617, 33, 8, 10, 76⟩,
  ⟨617, 40, 8, 10, 76⟩,
  ⟨617, 41, 8, 10, 86⟩,
  ⟨617, 64, 8, 10, 50⟩,
  ⟨617, 65, 8, 10, 76⟩,
  ⟨617, 72, 8, 10, 76⟩,
  ⟨617, 73, 8, 10, 86⟩,
  ⟨617, 96, 8, 10, 72⟩,
  ⟨617, 97, 8, 10, 82⟩,
  ⟨617, 104, 8, 10, 82⟩,
  ⟨617, 105, 8, 10, 76⟩,
  ⟨617, 512, 8, 10, 50⟩,
  ⟨617, 513, 8, 10, 76⟩,
  ⟨617, 520, 8, 10, 76⟩,
  ⟨617, 521, 8, 10, 86⟩,
  ⟨617, 544, 8, 10, 72⟩,
  ⟨617, 545, 8, 10, 82⟩,
  ⟨617, 552, 8, 10, 82⟩,
  ⟨617, 553, 8, 10, 76⟩,
  ⟨617, 576, 8, 10, 72⟩,
  ⟨617, 577, 8, 10, 82⟩,
  ⟨617, 584, 8, 10, 82⟩,
  ⟨617, 585, 8, 10, 76⟩,
  ⟨617, 608, 6, 10, 70⟩,
  ⟨617, 609, 4, 10, 66⟩,
  ⟨617, 616, 4, 10, 66⟩,
  ⟨617, 617, 0, 10, 50⟩,
  ⟨618, 2, 10, 6, 48⟩,
  ⟨618, 8, 10, 6, 48⟩,
  ⟨618, 10, 8, 8, 76⟩,
  ⟨618, 32, 8, 10, 50⟩,
  ⟨618, 34, 8, 10, 76⟩,
  ⟨618, 40, 8, 10, 76⟩,
  ⟨618, 42, 8, 10, 86⟩,
  ⟨618, 64, 8, 10, 50⟩,
  ⟨618, 66, 8, 10, 76⟩,
  ⟨618, 72, 8, 10, 76⟩,
  ⟨618, 74, 8, 10, 86⟩,
  ⟨618, 96, 8, 10, 72⟩,
  ⟨618, 98, 8, 10, 82⟩,
  ⟨618, 104, 8, 10, 82⟩,
  ⟨618, 106, 8, 10, 76⟩,
  ⟨618, 512, 8, 10, 50⟩,
  ⟨618, 514, 8, 10, 76⟩,
  ⟨618, 520, 8, 10, 76⟩,
  ⟨618, 522, 8, 10, 86⟩,
  ⟨618, 544, 8, 10, 72⟩,
  ⟨618, 546, 8, 10, 82⟩,
  ⟨618, 552, 8, 10, 82⟩,
  ⟨618, 554, 8, 10, 76⟩,
  ⟨618, 576, 8, 10, 72⟩,
  ⟨618, 578, 8, 10, 82⟩,
  ⟨618, 584, 8, 10, 82⟩,
  ⟨618, 586, 8, 10, 76⟩,
  ⟨618, 608, 6, 10, 70⟩,
  ⟨618, 610, 4, 10, 66⟩,
  ⟨618, 616, 4, 10, 66⟩,
  ⟨618, 618, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range617Keys : erdos1011PriceS10A5L5Range617Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range617Domain 617 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range617Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range617Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range617 {R J : Nat}
    (hR : 617 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range617Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range617Keys erdos1011PriceS10A5L5Range617Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range617
