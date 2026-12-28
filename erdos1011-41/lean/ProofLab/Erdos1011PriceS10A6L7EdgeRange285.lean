import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange285Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange285Table : List Erdos1011PriceWitness := [
  ⟨285, 1, 10, 6, 48⟩,
  ⟨285, 4, 10, 8, 48⟩,
  ⟨285, 5, 8, 8, 76⟩,
  ⟨285, 8, 8, 10, 48⟩,
  ⟨285, 9, 8, 10, 74⟩,
  ⟨285, 16, 8, 8, 50⟩,
  ⟨285, 17, 8, 8, 74⟩,
  ⟨285, 20, 8, 8, 76⟩,
  ⟨285, 21, 8, 10, 86⟩,
  ⟨285, 256, 8, 10, 48⟩,
  ⟨285, 257, 8, 10, 74⟩,
  ⟨285, 260, 8, 10, 74⟩,
  ⟨285, 261, 8, 10, 86⟩,
  ⟨285, 264, 8, 10, 74⟩,
  ⟨285, 265, 8, 10, 86⟩,
  ⟨285, 272, 8, 10, 74⟩,
  ⟨285, 273, 8, 10, 84⟩,
  ⟨285, 276, 8, 10, 86⟩,
  ⟨285, 277, 8, 10, 84⟩,
  ⟨286, 2, 8, 8, 46⟩,
  ⟨286, 4, 8, 8, 46⟩,
  ⟨286, 8, 8, 8, 46⟩,
  ⟨286, 10, 8, 10, 72⟩,
  ⟨286, 16, 8, 8, 46⟩,
  ⟨286, 18, 8, 8, 72⟩,
  ⟨286, 20, 8, 10, 72⟩,
  ⟨286, 256, 8, 8, 46⟩,
  ⟨286, 258, 8, 10, 72⟩,
  ⟨286, 260, 8, 10, 72⟩,
  ⟨286, 264, 8, 10, 72⟩,
  ⟨286, 266, 8, 10, 86⟩,
  ⟨286, 272, 8, 10, 72⟩,
  ⟨286, 274, 8, 10, 84⟩,
  ⟨286, 276, 8, 10, 86⟩,
  ⟨287, 1, 8, 6, 48⟩,
  ⟨287, 2, 8, 8, 48⟩,
  ⟨287, 4, 8, 8, 48⟩,
  ⟨287, 5, 6, 8, 80⟩,
  ⟨287, 8, 8, 8, 48⟩,
  ⟨287, 9, 6, 8, 80⟩,
  ⟨287, 10, 6, 8, 80⟩,
  ⟨287, 16, 8, 6, 48⟩,
  ⟨287, 17, 6, 8, 80⟩,
  ⟨287, 18, 6, 8, 80⟩,
  ⟨287, 20, 6, 8, 80⟩,
  ⟨287, 21, 6, 8, 96⟩,
  ⟨287, 256, 8, 8, 48⟩,
  ⟨287, 257, 6, 8, 80⟩,
  ⟨287, 258, 6, 8, 80⟩,
  ⟨287, 260, 6, 8, 80⟩,
  ⟨287, 261, 6, 10, 96⟩,
  ⟨287, 264, 6, 8, 80⟩,
  ⟨287, 265, 6, 10, 96⟩,
  ⟨287, 266, 6, 10, 96⟩,
  ⟨287, 272, 6, 8, 80⟩,
  ⟨287, 273, 6, 8, 96⟩,
  ⟨287, 274, 6, 10, 96⟩,
  ⟨287, 276, 6, 10, 96⟩,
  ⟨287, 277, 6, 10, 102⟩,
  ⟨288, 32, 10, 10, 28⟩,
  ⟨288, 256, 10, 12, 22⟩,
  ⟨288, 288, 0, 12, 24⟩,
  ⟨289, 1, 10, 8, 36⟩,
  ⟨289, 32, 10, 8, 36⟩,
  ⟨289, 33, 10, 10, 46⟩,
  ⟨289, 256, 8, 12, 32⟩,
  ⟨289, 257, 8, 12, 42⟩,
  ⟨289, 288, 8, 12, 42⟩,
  ⟨289, 289, 0, 12, 36⟩,
  ⟨290, 2, 10, 10, 34⟩,
  ⟨290, 32, 10, 10, 34⟩,
  ⟨290, 34, 10, 10, 44⟩,
  ⟨290, 256, 10, 12, 32⟩,
  ⟨290, 258, 8, 12, 44⟩,
  ⟨290, 288, 8, 12, 44⟩,
  ⟨290, 290, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange285Keys : erdos1011PriceS10A6L7EdgeRange285Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange285Domain 285 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange285Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange285Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange285 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 291) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange285Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange285Keys erdos1011PriceS10A6L7EdgeRange285Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange285
