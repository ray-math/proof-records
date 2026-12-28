import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range617Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range617Table : List Erdos1011PriceWitness := [
  ⟨617, 1, 8, 6, 40⟩,
  ⟨617, 8, 8, 6, 40⟩,
  ⟨617, 9, 8, 8, 64⟩,
  ⟨617, 32, 8, 8, 40⟩,
  ⟨617, 33, 8, 8, 64⟩,
  ⟨617, 40, 8, 8, 64⟩,
  ⟨617, 41, 8, 8, 72⟩,
  ⟨617, 64, 8, 8, 40⟩,
  ⟨617, 65, 8, 8, 64⟩,
  ⟨617, 72, 8, 8, 64⟩,
  ⟨617, 73, 8, 8, 72⟩,
  ⟨617, 96, 8, 8, 64⟩,
  ⟨617, 97, 8, 8, 72⟩,
  ⟨617, 104, 8, 8, 72⟩,
  ⟨617, 105, 8, 8, 64⟩,
  ⟨617, 512, 8, 8, 40⟩,
  ⟨617, 513, 8, 8, 64⟩,
  ⟨617, 520, 8, 8, 64⟩,
  ⟨617, 521, 8, 8, 72⟩,
  ⟨617, 544, 8, 8, 64⟩,
  ⟨617, 545, 8, 8, 72⟩,
  ⟨617, 552, 8, 8, 72⟩,
  ⟨617, 553, 8, 8, 64⟩,
  ⟨617, 576, 8, 8, 64⟩,
  ⟨617, 577, 8, 8, 72⟩,
  ⟨617, 584, 8, 8, 72⟩,
  ⟨617, 585, 8, 8, 64⟩,
  ⟨617, 608, 6, 8, 64⟩,
  ⟨617, 609, 4, 8, 58⟩,
  ⟨617, 616, 4, 8, 58⟩,
  ⟨618, 2, 8, 6, 40⟩,
  ⟨618, 8, 8, 6, 40⟩,
  ⟨618, 10, 8, 8, 64⟩,
  ⟨618, 32, 8, 8, 40⟩,
  ⟨618, 34, 8, 8, 64⟩,
  ⟨618, 40, 8, 8, 64⟩,
  ⟨618, 42, 8, 8, 72⟩,
  ⟨618, 64, 8, 8, 40⟩,
  ⟨618, 66, 8, 8, 64⟩,
  ⟨618, 72, 8, 8, 64⟩,
  ⟨618, 74, 8, 8, 72⟩,
  ⟨618, 96, 8, 8, 64⟩,
  ⟨618, 98, 8, 8, 72⟩,
  ⟨618, 104, 8, 8, 72⟩,
  ⟨618, 106, 8, 8, 64⟩,
  ⟨618, 512, 8, 8, 40⟩,
  ⟨618, 514, 8, 8, 64⟩,
  ⟨618, 520, 8, 8, 64⟩,
  ⟨618, 522, 8, 8, 72⟩,
  ⟨618, 544, 8, 8, 64⟩,
  ⟨618, 546, 8, 8, 72⟩,
  ⟨618, 552, 8, 8, 72⟩,
  ⟨618, 554, 8, 8, 64⟩,
  ⟨618, 576, 8, 8, 64⟩,
  ⟨618, 578, 8, 8, 72⟩,
  ⟨618, 584, 8, 8, 72⟩,
  ⟨618, 586, 8, 8, 64⟩,
  ⟨618, 608, 6, 8, 64⟩,
  ⟨618, 610, 4, 8, 58⟩,
  ⟨618, 616, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range617Keys : erdos1011PriceS10A4L5Range617Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range617Domain 617 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range617Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range617Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range617 {R J : Nat}
    (hR : 617 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range617Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range617Keys erdos1011PriceS10A4L5Range617Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range617
