import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range748Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range748Table : List Erdos1011PriceWitness := [
  ⟨748, 4, 6, 6, 44⟩,
  ⟨748, 8, 6, 6, 44⟩,
  ⟨748, 32, 6, 6, 44⟩,
  ⟨748, 36, 6, 8, 70⟩,
  ⟨748, 40, 6, 8, 70⟩,
  ⟨748, 64, 6, 6, 44⟩,
  ⟨748, 68, 6, 8, 70⟩,
  ⟨748, 72, 6, 8, 70⟩,
  ⟨748, 96, 6, 8, 70⟩,
  ⟨748, 100, 6, 8, 88⟩,
  ⟨748, 104, 6, 8, 88⟩,
  ⟨748, 128, 6, 6, 44⟩,
  ⟨748, 132, 6, 8, 70⟩,
  ⟨748, 136, 6, 8, 70⟩,
  ⟨748, 160, 6, 8, 70⟩,
  ⟨748, 164, 6, 8, 88⟩,
  ⟨748, 168, 6, 8, 88⟩,
  ⟨748, 192, 6, 8, 70⟩,
  ⟨748, 196, 6, 8, 88⟩,
  ⟨748, 200, 6, 8, 88⟩,
  ⟨748, 224, 4, 10, 86⟩,
  ⟨748, 228, 4, 10, 88⟩,
  ⟨748, 232, 4, 10, 88⟩,
  ⟨748, 512, 6, 6, 44⟩,
  ⟨748, 516, 6, 8, 70⟩,
  ⟨748, 520, 6, 8, 70⟩,
  ⟨748, 544, 6, 8, 70⟩,
  ⟨748, 548, 6, 8, 88⟩,
  ⟨748, 552, 6, 8, 88⟩,
  ⟨748, 576, 6, 8, 70⟩,
  ⟨748, 580, 6, 8, 88⟩,
  ⟨748, 584, 6, 8, 88⟩,
  ⟨748, 608, 4, 10, 86⟩,
  ⟨748, 612, 4, 10, 88⟩,
  ⟨748, 616, 4, 10, 88⟩,
  ⟨748, 640, 6, 8, 70⟩,
  ⟨748, 644, 6, 8, 88⟩,
  ⟨748, 648, 6, 8, 88⟩,
  ⟨748, 672, 4, 10, 86⟩,
  ⟨748, 676, 4, 10, 88⟩,
  ⟨748, 680, 4, 10, 88⟩,
  ⟨748, 704, 4, 10, 86⟩,
  ⟨748, 708, 4, 10, 88⟩,
  ⟨748, 712, 4, 10, 88⟩,
  ⟨748, 736, 4, 10, 80⟩,
  ⟨748, 740, 2, 10, 74⟩,
  ⟨748, 744, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range748Keys : erdos1011PriceS10A5L5Range748Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range748Domain 748 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range748Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range748Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range748 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 749) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range748Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range748Keys erdos1011PriceS10A5L5Range748Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range748
