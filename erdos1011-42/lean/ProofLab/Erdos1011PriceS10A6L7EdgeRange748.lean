import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange748Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange748Table : List Erdos1011PriceWitness := [
  ⟨748, 4, 6, 6, 48⟩,
  ⟨748, 8, 8, 6, 46⟩,
  ⟨748, 32, 8, 6, 46⟩,
  ⟨748, 36, 6, 6, 74⟩,
  ⟨748, 40, 6, 6, 76⟩,
  ⟨748, 64, 6, 6, 48⟩,
  ⟨748, 68, 6, 8, 72⟩,
  ⟨748, 72, 6, 6, 74⟩,
  ⟨748, 128, 6, 8, 46⟩,
  ⟨748, 132, 6, 8, 72⟩,
  ⟨748, 136, 6, 8, 72⟩,
  ⟨748, 160, 6, 8, 72⟩,
  ⟨748, 164, 6, 8, 88⟩,
  ⟨748, 168, 6, 8, 90⟩,
  ⟨748, 192, 6, 8, 72⟩,
  ⟨748, 196, 6, 8, 88⟩,
  ⟨748, 200, 6, 8, 88⟩,
  ⟨748, 512, 6, 8, 46⟩,
  ⟨748, 516, 6, 8, 72⟩,
  ⟨748, 520, 6, 8, 72⟩,
  ⟨748, 544, 6, 8, 72⟩,
  ⟨748, 548, 6, 8, 88⟩,
  ⟨748, 552, 6, 8, 90⟩,
  ⟨748, 576, 6, 8, 72⟩,
  ⟨748, 580, 6, 8, 88⟩,
  ⟨748, 584, 6, 8, 88⟩,
  ⟨748, 640, 6, 8, 72⟩,
  ⟨748, 644, 4, 10, 86⟩,
  ⟨748, 648, 6, 10, 88⟩,
  ⟨748, 672, 6, 10, 88⟩,
  ⟨748, 676, 4, 10, 90⟩,
  ⟨748, 680, 4, 10, 96⟩,
  ⟨748, 704, 4, 10, 86⟩,
  ⟨748, 708, 4, 10, 86⟩,
  ⟨748, 712, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange748Keys : erdos1011PriceS10A6L7EdgeRange748Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange748Domain 748 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange748Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange748Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange748 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 749) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange748Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange748Keys erdos1011PriceS10A6L7EdgeRange748Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange748
