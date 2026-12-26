import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange869Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange869Table : List Erdos1011PriceWitness := [
  ⟨869, 1, 8, 6, 46⟩,
  ⟨869, 4, 8, 4, 46⟩,
  ⟨869, 5, 6, 6, 76⟩,
  ⟨869, 32, 8, 6, 48⟩,
  ⟨869, 33, 6, 6, 76⟩,
  ⟨869, 36, 6, 6, 74⟩,
  ⟨869, 37, 6, 8, 90⟩,
  ⟨869, 64, 6, 8, 48⟩,
  ⟨869, 68, 6, 8, 74⟩,
  ⟨869, 256, 6, 8, 48⟩,
  ⟨869, 257, 6, 8, 74⟩,
  ⟨869, 260, 6, 8, 74⟩,
  ⟨869, 261, 6, 8, 90⟩,
  ⟨869, 288, 6, 8, 74⟩,
  ⟨869, 289, 6, 8, 90⟩,
  ⟨869, 292, 6, 8, 88⟩,
  ⟨869, 293, 6, 8, 96⟩,
  ⟨869, 320, 6, 8, 74⟩,
  ⟨869, 324, 6, 8, 90⟩,
  ⟨869, 512, 6, 8, 48⟩,
  ⟨869, 513, 6, 8, 74⟩,
  ⟨869, 516, 6, 8, 74⟩,
  ⟨869, 517, 6, 8, 90⟩,
  ⟨869, 544, 6, 8, 74⟩,
  ⟨869, 545, 6, 8, 90⟩,
  ⟨869, 548, 6, 8, 88⟩,
  ⟨869, 549, 6, 8, 96⟩,
  ⟨869, 576, 6, 8, 74⟩,
  ⟨869, 580, 6, 8, 90⟩,
  ⟨869, 768, 6, 8, 74⟩,
  ⟨869, 769, 6, 10, 90⟩,
  ⟨869, 772, 6, 8, 90⟩,
  ⟨869, 773, 6, 10, 96⟩,
  ⟨869, 800, 6, 10, 90⟩,
  ⟨869, 801, 4, 10, 96⟩,
  ⟨869, 804, 6, 10, 94⟩,
  ⟨869, 805, 6, 10, 92⟩,
  ⟨869, 832, 4, 10, 86⟩,
  ⟨869, 836, 4, 10, 92⟩,
  ⟨870, 2, 8, 6, 46⟩,
  ⟨870, 4, 6, 6, 48⟩,
  ⟨870, 32, 6, 6, 48⟩,
  ⟨870, 34, 6, 6, 74⟩,
  ⟨870, 36, 6, 8, 72⟩,
  ⟨870, 64, 8, 6, 46⟩,
  ⟨870, 66, 6, 6, 76⟩,
  ⟨870, 68, 6, 6, 74⟩,
  ⟨870, 256, 6, 8, 46⟩,
  ⟨870, 258, 6, 8, 72⟩,
  ⟨870, 260, 6, 8, 72⟩,
  ⟨870, 288, 6, 8, 72⟩,
  ⟨870, 290, 6, 8, 88⟩,
  ⟨870, 292, 6, 8, 88⟩,
  ⟨870, 320, 6, 8, 72⟩,
  ⟨870, 322, 6, 8, 90⟩,
  ⟨870, 324, 6, 8, 88⟩,
  ⟨870, 512, 6, 8, 46⟩,
  ⟨870, 514, 6, 8, 72⟩,
  ⟨870, 516, 6, 8, 72⟩,
  ⟨870, 544, 6, 8, 72⟩,
  ⟨870, 546, 6, 8, 88⟩,
  ⟨870, 548, 6, 8, 88⟩,
  ⟨870, 576, 6, 8, 72⟩,
  ⟨870, 578, 6, 8, 90⟩,
  ⟨870, 580, 6, 8, 88⟩,
  ⟨870, 768, 6, 8, 72⟩,
  ⟨870, 770, 6, 10, 88⟩,
  ⟨870, 772, 4, 10, 86⟩,
  ⟨870, 800, 4, 10, 86⟩,
  ⟨870, 802, 4, 10, 90⟩,
  ⟨870, 804, 4, 10, 86⟩,
  ⟨870, 832, 6, 10, 88⟩,
  ⟨870, 834, 4, 10, 96⟩,
  ⟨870, 836, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange869Keys : erdos1011PriceS10A6L7EdgeRange869Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange869Domain 869 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange869Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange869Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange869 {R J : Nat}
    (hR : 869 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange869Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange869Keys erdos1011PriceS10A6L7EdgeRange869Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange869
