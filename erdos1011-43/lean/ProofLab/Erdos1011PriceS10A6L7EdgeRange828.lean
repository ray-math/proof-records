import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange828Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange828Table : List Erdos1011PriceWitness := [
  ⟨828, 4, 6, 6, 44⟩,
  ⟨828, 8, 6, 6, 44⟩,
  ⟨828, 16, 6, 6, 44⟩,
  ⟨828, 20, 6, 8, 70⟩,
  ⟨828, 32, 6, 6, 44⟩,
  ⟨828, 36, 6, 6, 70⟩,
  ⟨828, 40, 6, 8, 70⟩,
  ⟨828, 256, 6, 6, 44⟩,
  ⟨828, 260, 6, 8, 70⟩,
  ⟨828, 264, 6, 8, 70⟩,
  ⟨828, 272, 6, 8, 70⟩,
  ⟨828, 276, 6, 8, 88⟩,
  ⟨828, 288, 6, 8, 70⟩,
  ⟨828, 292, 6, 8, 86⟩,
  ⟨828, 296, 6, 8, 88⟩,
  ⟨828, 512, 6, 6, 44⟩,
  ⟨828, 516, 6, 8, 70⟩,
  ⟨828, 520, 6, 8, 70⟩,
  ⟨828, 528, 6, 8, 70⟩,
  ⟨828, 532, 6, 8, 88⟩,
  ⟨828, 544, 6, 8, 70⟩,
  ⟨828, 548, 6, 8, 86⟩,
  ⟨828, 552, 6, 8, 88⟩,
  ⟨828, 768, 6, 8, 70⟩,
  ⟨828, 772, 6, 8, 88⟩,
  ⟨828, 776, 4, 10, 88⟩,
  ⟨828, 784, 4, 10, 88⟩,
  ⟨828, 788, 4, 10, 94⟩,
  ⟨828, 800, 6, 8, 88⟩,
  ⟨828, 804, 6, 10, 94⟩,
  ⟨828, 808, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange828Keys : erdos1011PriceS10A6L7EdgeRange828Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange828Domain 828 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange828Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange828Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange828 {R J : Nat}
    (hR : 828 ≤ R ∧ R < 829) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange828Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange828Keys erdos1011PriceS10A6L7EdgeRange828Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange828
