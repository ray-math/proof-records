import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange127Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 4, 4, 42⟩,
  ⟨127, 2, 4, 4, 42⟩,
  ⟨127, 4, 4, 4, 42⟩,
  ⟨127, 5, 4, 6, 64⟩,
  ⟨127, 8, 4, 4, 42⟩,
  ⟨127, 9, 4, 6, 64⟩,
  ⟨127, 10, 4, 6, 64⟩,
  ⟨127, 16, 4, 4, 42⟩,
  ⟨127, 18, 4, 6, 64⟩,
  ⟨127, 20, 4, 6, 64⟩,
  ⟨127, 32, 4, 4, 42⟩,
  ⟨127, 33, 4, 6, 64⟩,
  ⟨127, 34, 4, 6, 64⟩,
  ⟨127, 36, 4, 6, 64⟩,
  ⟨127, 37, 4, 8, 82⟩,
  ⟨127, 40, 4, 6, 64⟩,
  ⟨127, 41, 4, 8, 82⟩,
  ⟨127, 42, 4, 8, 82⟩,
  ⟨127, 48, 4, 6, 64⟩,
  ⟨127, 50, 4, 8, 82⟩,
  ⟨127, 52, 4, 8, 82⟩,
  ⟨127, 64, 4, 4, 42⟩,
  ⟨127, 65, 4, 6, 64⟩,
  ⟨127, 66, 4, 6, 64⟩,
  ⟨127, 68, 4, 6, 64⟩,
  ⟨127, 69, 4, 8, 82⟩,
  ⟨127, 72, 4, 6, 64⟩,
  ⟨127, 73, 4, 8, 82⟩,
  ⟨127, 74, 4, 8, 82⟩,
  ⟨127, 80, 4, 6, 64⟩,
  ⟨127, 82, 4, 8, 82⟩,
  ⟨127, 84, 4, 8, 82⟩,
  ⟨127, 96, 4, 6, 64⟩,
  ⟨127, 97, 4, 8, 82⟩,
  ⟨127, 98, 4, 8, 82⟩,
  ⟨127, 100, 4, 8, 82⟩,
  ⟨127, 101, 4, 10, 96⟩,
  ⟨127, 104, 4, 8, 82⟩,
  ⟨127, 105, 4, 10, 96⟩,
  ⟨127, 106, 4, 10, 96⟩,
  ⟨127, 112, 4, 8, 82⟩,
  ⟨127, 114, 4, 10, 96⟩,
  ⟨127, 116, 4, 10, 96⟩,
  ⟨128, 128, 0, 12, 12⟩,
  ⟨129, 1, 10, 10, 26⟩,
  ⟨129, 128, 10, 12, 22⟩,
  ⟨129, 129, 0, 12, 24⟩,
  ⟨130, 2, 10, 10, 26⟩,
  ⟨130, 128, 10, 12, 22⟩,
  ⟨130, 130, 0, 12, 24⟩,
  ⟨131, 1, 10, 10, 32⟩,
  ⟨131, 2, 10, 10, 32⟩,
  ⟨131, 128, 10, 10, 32⟩,
  ⟨131, 129, 8, 12, 44⟩,
  ⟨131, 130, 8, 12, 44⟩,
  ⟨132, 4, 10, 10, 26⟩,
  ⟨132, 128, 10, 12, 22⟩,
  ⟨132, 132, 0, 12, 24⟩,
  ⟨133, 1, 10, 8, 34⟩,
  ⟨133, 4, 10, 8, 34⟩,
  ⟨133, 5, 10, 10, 44⟩,
  ⟨133, 128, 8, 12, 32⟩,
  ⟨133, 129, 8, 12, 42⟩,
  ⟨133, 132, 8, 12, 42⟩,
  ⟨133, 133, 0, 12, 36⟩,
  ⟨134, 2, 10, 10, 32⟩,
  ⟨134, 4, 10, 10, 32⟩,
  ⟨134, 128, 10, 10, 32⟩,
  ⟨134, 130, 8, 12, 44⟩,
  ⟨134, 132, 8, 12, 44⟩,
  ⟨135, 1, 10, 8, 40⟩,
  ⟨135, 2, 10, 10, 40⟩,
  ⟨135, 4, 10, 8, 40⟩,
  ⟨135, 5, 8, 10, 60⟩,
  ⟨135, 128, 10, 10, 40⟩,
  ⟨135, 129, 8, 10, 60⟩,
  ⟨135, 130, 8, 10, 60⟩,
  ⟨135, 132, 8, 10, 60⟩,
  ⟨135, 133, 8, 10, 64⟩]

theorem erdos1011PriceS9A6L5EdgeRange127Keys : erdos1011PriceS9A6L5EdgeRange127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange127Domain 127 9 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange127Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange127Keys erdos1011PriceS9A6L5EdgeRange127Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange127
