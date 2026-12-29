#![allow(clippy::cognitive_complexity)]
#![allow(clippy::too_many_arguments)]
#![allow(clippy::type_complexity)]
#![forbid(unsafe_code)]
#![deny(unreachable_pub)]

use std::{fmt::Debug, hash::Hash, mem::size_of};

use num_traits::{AsPrimitive, PrimInt, Unsigned};
#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};
#[cfg(feature = "wincode")]
use wincode::{SchemaRead, SchemaWrite};

mod itemset;
mod pager;
mod stategraph;
pub mod statetable;

#[cfg(test)]
mod test_utils;

pub use crate::{
    stategraph::StateGraph,
    statetable::{Action, Conflicts, StateTable, StateTableError, StateTableErrorKind},
};
use cfgrammar::yacc::YaccGrammar;

macro_rules! IdxNewtype {
    ($(#[$attr:meta])* $n: ident) => {
        $(#[$attr])*
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        #[cfg_attr(feature="serde", derive(Serialize, Deserialize))]
        #[cfg_attr(feature="wincode", derive(SchemaRead, SchemaWrite))]
        pub struct $n<T>(pub T);

        impl<T: PrimInt + Unsigned> From<$n<T>> for usize {
            fn from($n(st): $n<T>) -> Self {
                debug_assert!(size_of::<usize>() >= size_of::<T>());
                num_traits::cast(st).unwrap()
            }
        }

        impl<T: PrimInt + Unsigned> From<$n<T>> for u32 {
            fn from($n(st): $n<T>) -> Self {
                debug_assert!(size_of::<u32>() >= size_of::<T>());
                num_traits::cast(st).unwrap()
            }
        }

        impl<T: PrimInt + Unsigned> $n<T> {
            pub fn as_storaget(&self) -> T {
                let $n(st) = self;
                *st
            }
        }
    }
}

IdxNewtype!(
    /// A type specifically for state table indices.
    ///
    /// It is guaranteed that `StIdx` can be converted, without loss of precision, to `usize` with
    /// the idiom `usize::from(...)`.
    StIdx
);

#[derive(Clone, Copy)]
#[non_exhaustive]
pub enum Minimiser {
    Pager,
}

pub fn from_yacc<StorageT: 'static + Debug + Hash + PrimInt + Unsigned>(
    grm: &YaccGrammar<StorageT>,
    m: Minimiser,
) -> Result<LRTable<StorageT>, StateTableError<StorageT>>
where
    usize: AsPrimitive<StorageT>,
{
    match m {
        Minimiser::Pager => {
            let sgraph: StateGraph<StorageT> = pager::pager_stategraph(grm);
            let (stable, conflicts) = StateTable::build_table(grm, &sgraph)?;
            Ok(LRTable {
                sgraph,
                stable,
                conflicts,
            })
        }
    }
}

#[non_exhaustive]
pub struct LRTable<StorageT>
where
    StorageT: 'static + Hash + PrimInt + Unsigned,
    usize: AsPrimitive<StorageT>,
{
    pub sgraph: StateGraph<StorageT>,
    pub stable: StateTable<StorageT>,
    pub conflicts: Conflicts<StorageT>,
}

impl<StorageT> LRTable<StorageT>
where
    StorageT: 'static + Hash + PrimInt + Unsigned,
    usize: AsPrimitive<StorageT>,
{
    /// Return a struct containing all conflicts.
    pub fn conflicts(&self) -> &Conflicts<StorageT> {
        &self.conflicts
    }
}
